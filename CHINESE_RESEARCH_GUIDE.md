# `grh-compact` 广义黎曼猜想形式化证明的中文数学研究指南

> **当前研究状态声明（Current Research Status）**：本文档为 AI 辅助的传统数学重构项目（对应上游冻结 Lean 4 形式化证明 `grh-compact`，commit `72fead102f663d5c7a407964a13dc0cf9d977207`）的中文数学导读。当前权威评估结论为 **Outcome C——工作中的传统数学重构，若干关键接口的数学完备性尚未最终确定**（详见 [`RESEARCH_STATUS.md`](RESEARCH_STATUS.md) 与 [`verification/SOURCE_FIDELITY_COMPLETION_REPORT.md`](verification/SOURCE_FIDELITY_COMPLETION_REPORT.md)）。上游报告已通过 Lean `v4.35.0` 与 Comparator 机械验证；本项目核验了冻结源码身份，但**未在本地独立重跑完整 Lean 编译，亦未经过独立人类数学同行评审**。

---

## 一、 整体逻辑主干：从“大小 vs. 整除性”到 GRH

`grh-compact` 证明了所有模 $q \ge 1$ 的狄利克雷 $L$-函数在 $\operatorname{Re}(s) > 1/2$ 内无零点（除主特征在 $s=1$ 的单极点），从而由函数方程推出广义黎曼猜想（GRH）与经典黎曼猜想（RH）。其核心数学架构由**解析归约**与**三大自守支柱（定理 A、B、C）**构成。

### 1. 第一步：解析归约（第 3 章）
给定模 $q$ 的特征 $\chi$ 与 $\operatorname{Re}(\rho) > 1/2$，先提升至模 $N_0 = 18480 q$，取固定小参数 $\varepsilon = (\min(\operatorname{Re}\rho, 1) - 1/2)/51 \in (0, 1/100)$，令 $\beta = 1/2 + 8\varepsilon < \operatorname{Re}\rho$。
对**每一个**满足 $d \equiv N_0/2 - 1 \pmod{N_0}$ 的素数 $d$（自动满足 $d \equiv 7 \pmod 8$ 且所有 $p \mid 6N_0$ 在虚二次域 $K = \mathbb{Q}(\sqrt{-d})$ 中分裂），定义非负非分裂素数权
$$\lambda_{d, M}(n) := \mathbf{1}_{n \equiv 1 \pmod M}\Lambda(n)\bigl(1 - \chi_d(n)\bigr) \ge 0$$
与归一化余项
$$R_{d, M}(x) := \sum_{1 \le n \le x} \lambda_{d, M}(n)\left(\frac{1}{n} - \frac{1}{x}\right) - \frac{\log x}{\varphi(M)} - \operatorname{Re}\mathcal{M}_{d, M}(1).$$
- **单侧判据（`entireL_ne_zero_of_primeError_le`）**：只要对**每个**素数 $d \equiv N_0/2 - 1 \pmod{N_0}$ 均存在阈值 $X_0(d)$ 使 $R_{d, N_0}(x) \le x^{\beta - 1}$（$x \ge X_0(d)$），即可推出 $\widetilde{L}(\rho, \chi) \neq 0$。
- **如何绕过 Siegel 零点**：对给定的 $\rho$，利用高斯 theta 级数 $\theta_j(\chi, t)$ 的 Mellin 变换、Hadamard 三线定理（在带域 $\frac{1}{2} \le \operatorname{Re}(z) \le 2$ 上）以及 Jacobi 符号平滑二阶矩的零点密度估计（`ZeroFreeTwist.lean`），选取一个特定的素数 $d = d(\rho)$，使所有扭转 $\widetilde{L}(s, \xi \otimes \chi_d)$ 在区域 $\{\operatorname{Re}(s) \ge \beta,\ |\operatorname{Im}(s)| \le |\operatorname{Im}(\rho)|\}$ 内无零点。此时 $R_{d, N_0}(e^v)$ 的 Laplace 变换在实轴 $(\beta, 1)$ 上的留数
  $$r(u) = \frac{1}{\varphi(N_0)u(1-u)}\sum_{\xi \pmod{N_0}} \operatorname{ord}_u \widetilde{L}(s, \xi) \ge 0$$
  恒非负（哪怕 $L(s, \xi)$ 存在实零点/Siegel 零点也只会让 $r(u)$ 更大！），从而可以直接应用允许非负实留数的 Landau 正测度引理（`IsPolar.landau`）得到 $r(\rho) = 0$，矛盾。

### 2. 第二步：为什么 CM 椭圆曲线 theta 函数的导数能编码素数分布？（第 4–5 章）
在虚二次域 $K = \mathbb{Q}(\sqrt{-d})$ 中，由于 $18480 \mid N_0$ 且 $d \equiv N_0/2 - 1 \pmod{N_0}$，所有非分裂素数都满足 $p \ge 13$。在具有 $\mathcal{O}_K$ 复乘的椭圆曲线 $\mathcal{E}$ 上，对每个非分裂素数 $p$，其形式群 $\widehat{\mathcal{E}}$ 为高度 $2$ 的超奇异形式群，其 $p$-进收敛半径指数 $\rho_p$ 严格优于指数分次幂 $\frac{1}{p-1}$，且精确满足恒等式（`hasSum_live_inv_pow`）：
$$\frac{1}{p - 1} - \rho_p = \frac{1 - \chi_d(p)}{2}\sum_{e \in \mathrm{Live}(p)} p^{-e} > 0,$$
而在分裂素数处该差值恒为 $0$。
在分圆 CM 域 $E = K(\zeta_{N_1})$（无穷素点集 $\Phi \cong (\mathbb{Z}/N_1\mathbb{Z})^\times$）上，Frobenius 作用将无穷素点 $\sigma$ 与 $(-p^e)\sigma$ 耦合。如果所有无穷素点的权重相等，Frobenius 耦合会抵消 $100\%$ 的超奇异整除增益；而通过引入**非对称权重**——在 `tops`（$\equiv 1 \pmod{N_0}$）上放置长权重 $a \approx xb$，在通过 Behrend 球面法构造的无三项等差短弧子集 `thick`（$\subseteq \{\equiv -1 \pmod{N_0}\}$）上放置 $a/x$，其余处放置 $a/x_1$——扣减耦合代价后恰好暴露出精确的 Cesàro 素数和：
$$\mathcal{R} = a\Bigl(\#\mathrm{thick}\cdot\bigl(R_{d, N_0}(x) - R_{d, N_0}(x_1)\bigr) + \#\mathrm{tops}\cdot R_{d, 1}(x_1)\Bigr).$$
**双尺度 $(x, x_1)$ 的根本作用**：在 $R_{d, N_0}(x) - R_{d, N_0}(x_1)$ 中，包含所有 $\frac{L'}{L}(1, \xi)$ 的未知常数 $\operatorname{Re}\mathcal{M}_{d, N_0}(1)$ 精确抵消；而模 $1$ 的常数 $\operatorname{Re}\mathcal{M}_{d, 1}(1) = -1 - \ell_d$ 恰好与 CM 椭圆曲线的 Chowla–Selberg 周期常数 $\ell_d$ 精确抵消！

### 3. 第三步：三大支柱定理 A、B、C 与主不等式 $(\star)$（第 6–14 章）
在从不定酉群 $U(r)$（尖点形式空间 `rows`，维数 $d_T$）到正定酉群 $U(r + mt)$ 的 $m \in [\sqrt{x}, 2\sqrt{x}]$ 步 theta 提升链 $\Theta_\vartheta$ 上（由正定酉群 $U(k)$ 上的代数模形式空间 $C = \mathrm{Column}$ 经 Poincaré 级数 $P_s$ 生成）：
- **定理 A（短形式，`Data.short_forms`）**：通过 $m$ 步 Kudla 跷跷板恒等式、用 Frobenius 扭转缩放 Hecke 算子修复惰性素数 $p^e \equiv -1 \pmod{N_0}$ 的 `tops` 碰撞、并用分裂素数水平 $\log N \approx m(\bar{w} + G)$ 抵消 Stirling 阶乘与周期主项，存在有理缩放因子 $q > 0$ 使 $B_s = q P_s$ 满足 $\|\Theta_1(B_s\varphi)\|_\sigma^2 \le \exp(h_{\mathrm{main}} - m\mathcal{R} + L)$ 且对所有与 $\ell$ 互素的扭转 $\vartheta$ 具有一致的 $\ell$-进指标界 $\delta \le |T|\dim_{\mathbb{C}}(C)\mathcal{B}$。
- **定理 B（足够多形式，`Data.enough_forms`）**：利用截断离散级数 Bessel 核与 Tate 单侧阿代尔 Poisson 求和建立锐二阶矩，再由次模贪心覆盖引理（`exists_few_translates`）得到有限平移集 $T \subseteq \mathsf{G}$ 满足
  $$|T|\,\dim_{\mathbb{C}}(C) \le 5\, d_T \log(1 + b^2), \qquad \dim_{\mathbb{C}}\!\left(\sum_{s \in T}\operatorname{im} P_s\right) \ge \left(1 - \frac{4}{b^2}\right)d_T.$$
  （注意维数比因子 $\dim_{\mathbb{C}}(C) / d_T$ 不可或缺，它直接与定理 A(b) 的指标界相乘得到 $\delta \le 5 d_T \log(1 + b^2)\mathcal{B}$。）
- **定理 C（整形式必长，`Data.integral_forms_long`）**：对任意 $n \ge (1 - 4/b^2)d_T$ 个线性无关的 `rows` 元素，有 $d_T(h_{\mathrm{main}} - 3L) \le V + 2\delta$。其核心机制是**全局族高度 `HeightLe`**（第 8 章）：通过单个与嵌入 $\iota : \mathbb{C} \simeq \overline{\mathbb{Q}}_\ell$ 无关的未扭转 Gram 行列式见证元 $H \in \overline{\mathbb{Q}}^\times$，把依赖于每个 $\iota$ 的反分圆扭转族 $\theta_\iota$ 统一纳入同一个有理数乘积公式；Hermitian 内积在 $\iota$ 与 $\iota \circ \mathrm{conj}$ 处的双侧清分母产生精确因子 $2\delta$；通过跷跷板三角与三次 Green 特征扭转的内形式迹刚性将 $m$ 步链体积分解为 $m$ 个正定单步提升体积；通过压缩 Gram 算子（第一因子使用共轭嵌入 $c\sigma c$）与 Behrend 打包的锐 Katz 整除性精确偿还主高度 $-d_T h_{\mathrm{main}}$；通过双辅助素数 $g_0 \neq g_1$、无 patching Galois 表示（使用组合特征归一化与离散自守成分，含残余成分）、单辅助素数形变排除冒名提升、利用 CM 自对偶化归到奇分圆 $\Sha$（从而绕过 Vandiver 猜想）以及 Breuil–Kisin 晶体杯积界控制同余分母。
- **主不等式 $(\star)$ 与收尾（第 14 章）**：联立定理 A、B、C，缺失维数项 $(d_T - n)(-h) \le \frac{4}{b^2}d_T \cdot b^2 x^{99} = 4 x^{99} d_T$ 中 $b^2$ 抵消，庞大主项 $d_T h_{\mathrm{main}} \asymp d_T x^{4.5} fa\log b$ 精确抵消，留下 $m\mathcal{R} \le f a (\log b)^5$。最后利用极性函数的二次对数窗矩引理（`IsPolar.exists_window_sub_mul_le`）在 $[10^6\log x, (10^6\log x)^2]$ 中选取 $\log x_1$ 消去 $x_1$ 项，除以 $m \cdot a \cdot \#\mathrm{thick}$ 得到 $R_{d, N_0}(x) \le x^{8\varepsilon - 1/2}$，代入单侧判据即完成归约。

---

## 二、 现有重构边界与验证说明

根据最新权威评估（[`verification/SOURCE_FIDELITY_COMPLETION_REPORT.md`](verification/SOURCE_FIDELITY_COMPLETION_REPORT.md)），本项目已完成全部主体章节与独立支柱手稿（[`paper/main.pdf`](paper/main.pdf)、[`paper/Theorem_A.pdf`](paper/Theorem_A.pdf)、[`paper/Theorem_B.pdf`](paper/Theorem_B.pdf)、[`paper/Theorem_C.pdf`](paper/Theorem_C.pdf)）及支撑研究笔记（[`research/`](research/)）的撰写，并纳入了多处实质性数学修复（详见 [`verification/FINAL_ADJUDICATION_AND_REPAIR.md`](verification/FINAL_ADJUDICATION_AND_REPAIR.md)）：

- **已核验并修复的关键部分**：极窗可去性条件、晶体字母根相容性与分支不等式、Galois 附加的组合特征归一化、经由离散成分（含残余成分）的球面附加论证、使用共轭嵌入 $c\sigma c$ 的阿基米德压缩 Gram 估计、有限素点高度归一化，以及可容许数据与解析收尾论证。
- **数学完备性尚未最终确定的接口（Outcome C）**：完整短形式估计、完整足够多形式二阶矩估计、精确实时内形式迹比较、粗糙行高度构造、互补 theta 交换与体积分解、锐单步提升高度估计、带标签分歧 Galois 相容性，以及整适族（`IsFitFamily`）构造的部分细节。
- **条件性结论**：主手稿中由上述定量输入推导五个 RH / Dirichlet-GRH 导出定理的解析论证，仍**以相应定量输入定理为条件**。

此前阶段性审计记录已被当前权威评估（[`verification/SOURCE_FIDELITY_COMPLETION_REPORT.md`](verification/SOURCE_FIDELITY_COMPLETION_REPORT.md) 与 [`verification/FINAL_ADJUDICATION_AND_REPAIR.md`](verification/FINAL_ADJUDICATION_AND_REPAIR.md)）取代。欢迎数学研究者基于主手稿、源码映射（[`verification/proof_mapping.csv`](verification/proof_mapping.csv)）与当前评估报告进行独立审校。
