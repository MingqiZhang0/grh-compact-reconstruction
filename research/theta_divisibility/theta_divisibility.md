# From CM parameters to prime gains

This exposition uses the compact source at the pinned commit in SOURCE_BASELINE.md. It summarizes the argument of Chapter 5 with the proof files linked below. Write \(v_p(p)=1\) and use the corresponding absolute value \(p^{-v_p(\cdot)}\).

## Formal coordinates and theta products

For a compact CM lattice and any prime, the normalized parameter theorem gives \(e>0\), \(\varpi\) of norm \(p^{-\rho_p}\), and integral one-variable series \(S,E\) with \(S(0)=0\), \(S-S^{p^e}=X+\pi E\), \(p^{-1}\le|\pi|<1\). It comes from \(T\) in the integral parameter ring with \(T(\varpi X)=\varpi S(X)\). For nonsplit \(p\ge13\) one also has \(|\pi|=p^{(\chi_K(p)-1)/2}\) and the logarithmic normal form
\[
\psi=u_0X^2+u_1S^{p+1}+u_2S^{p+p^e}+\pi R,\quad \psi(0)=0.
\]
Here \(e=1\) at \(p=d\); in the inert case \(e=2,\ u_0=0,\ |u_1|=1\). For each \(n\) prime to \(p\), the theorem chooses \(N,\kappa\), with \(|N|=1\) and \(|\kappa\pi|=p^{-1/(p-1)}\). For every \(y\) with \(ny\) in the lattice it gives an integral \(V_y\) such that
\[
\operatorname{rescale}_{\varpi}\operatorname{Taylor}_{\iota_p}(\operatorname{twistedTranslate}(1,y,\theta_C))
=\operatorname{rescale}_{N}\bigl(\exp(\kappa\psi)V_y\bigr).
\]
The translation and both rescalings enter before taking products. See [formal parameter](../gap01/A1_1_parent_proof.md) and [theta normal form](../gap01/A1_2_parent_proof.md).

The arithmetic lattice for frame vectors is \(E\cap\alpha\widehat{\mathcal O_E}\). The Hermitian frame scalar \(m\) is the diagonal of the Gram sum \(\sum_i c_i\sigma(v_i)\overline{\tau(v_i)}\). The cyclotomic correction makes every scalar \(m\ge(dN_1)^6(R+1)\) attainable with \(c_i\ge R\), and yields a vector with every period-scaled conjugate a local unit. For the Frobenius calculation one uses the tight-frame row identities with expanded multiplicities and frame scalar prime to \(p\). The period factor is \(s_1=s_0/u_0\) and the jet scale is \(s_1(2\pi/\sqrt d)^{1/2}/\Omega_0\). See [arithmetic frames](../gap01/tight_frames.md).

For \(\chi_K(p)\ne1\), a product \(\Theta\) in Parameters.thetaProducts with \(\delta=1\) and \(r\le1\) satisfies Parameters.thetaProducts_normal_form. Use \(P_e\sigma=\mathrm{placeOfInt}(-p^e)\sigma\) and \(S_B=\{e\le\log_p^{\rm Nat}B:e\text{ odd or }p=d\}\). Inserting zero-constant-term integral series \(Z_{\sigma,a}\) into \(\Theta(\varpi Z)\) is integral through degree \(B\) if \(\sum_{\sigma,a} Z_{\sigma,a}^{p^e}Z_{P_e\sigma,a}\) vanishes under every map to a characteristic-\(p\) ring killing the constant \(\pi\). Frobenius expands the reduced normal form into precisely the coupling families treated by this condition. The factor \(\kappa\pi\) then has enough valuation to compensate for the exponential factorials. For inert \(p\) and \(r=1\) the theorem also identifies the exact reduced derivative support in the logarithm: the monomials indexed by odd \(e\) and the partner of the differentiated variable. CMLattice.jet_theta_prod_integral separately gives factorial-weighted jet integrality at all primes with its own translation and rescaling constraints. See [null-cone and all-prime jet integrality](../gap01/A1_3_parent_proof.md).

## Coupling cost and jet valuation

The Schur entry is a differentiation functional \(Q(\partial)\Theta(0)\). Evaluating the row-substituted product of minors in the auxiliary variables at an integral point of maximal coefficient norm bounds its Schur coordinates. At each height and place apply a row matrix to this point and charge the exceptional pairs with a factor of \(p\) at one endpoint. The matrices kill the remaining couplings universally. Their determinant bound follows by imposing linear constraints into a product of principal ideals over the valuation ring. For a directed pair the height-one allocation, compulsory scalar condition, and higher-column allocation cost
\[
\min(t_\sigma/p^e,r_\tau+t_\tau),\quad r_\sigma/p^e,\quad
\min(B_\sigma/p^e,B_\tau),
\]
respectively. Here \(t_\sigma\) counts height-one columns outside the exceptional set and \(r_\sigma,B_\sigma\) count other columns and boxes. The first and last terms are obtained by choosing the cheaper side. See [null-coupling frames](../gap01/null_coupling_frames.md).

Let \(C_e\) be their sum, \(|\theta|=p^\omega\), and \(m_{\rm charge}\) the sum of charges on the output tableau. The chain rule for the tilted minor product pulls out \(\varpi^B p^{m_{\rm charge}}\prod_{\sigma,h}\det(M_{\sigma,h})^{\kappa(\sigma,h)}\). Null-cone integrality bounds the coefficients in its remaining jet. The factorial multiplies each coefficient, and Legendre's digit-sum formula gives the uniform loss \(fN^3(\log_p^{\rm Nat} B+1)\) for output rank \(N\) and \(f\) places. The resulting entry valuation is at least
\[
 (1/(p-1)-\rho_p)B+\omega\sum_{e,\sigma}C_e(\sigma,P_e\sigma)
       -fN^3(\log_p^{\rm Nat} B+1)-m_{\rm charge}.
\]
The general argument only requires the null-cone hypothesis and positive norms for the two scales. In the theta specialization \(\theta=\pi\) and \(\omega=(\chi_K(p)-1)/2\). See [Schur-jet valuation](../gap01/schur_jet_valuation.md).

## Specialized gains

The lift has \(a\) columns of height one at each top and the other boxes number \(kw_\sigma+O(x^{60})\), with the exact one-sided estimates in the specialized proof. The positive parts arise by subtracting a minimum from the live geometric contribution. The geometric sum uses positive live exponents, while the ramified coupling sum also includes zero and its contribution is absorbed in the explicit loss. Pairs of eligible tops can consume the height-one contribution and are charged through the collision sum. For an inert served prime, marking one from each conjugate pair of top primes makes the outside collision sum zero. For other small nonsplit primes a geometric tail bounds it. The marked local gauge uses the exact split Hecke transfer reconstructed in the specialized proof.

With \(\mathcal L=\{e>0:e\text{ odd or }p=d\}\), the exact local ask is \((1-\chi_K(p))/2\) times the sum of \((y/p^e-w_{P_e\sigma})_+\) over \(\mathcal L\). The gain sums the asks for \(y=a\) over the tops and \(k\) times the asks for \(y=w_\sigma\) over all places, multiplied by \(m\). Since \(\Lambda(p^e)=\log p\), grouping the prime-power terms with weight \(1-\chi_K(p^e)\) yields \(\operatorname{primeSum}(y,\sigma)=2\sum_{p<U}\operatorname{ask}_p(y,\sigma)\log p\) for \(y\le a\), \(U\ge\lceil x_1\rceil\), with the sum over primes. See [jet exponents and prime gains](../gap01/jet_exponent_and_prime_gains.md) for the exact error and gauge inequalities.

The current verification boundaries for the finite theta and Hecke interfaces are recorded in [`verification/SOURCE_FIDELITY_COMPLETION_REPORT.md`](../../verification/SOURCE_FIDELITY_COMPLETION_REPORT.md).

The finite-theta proof identifies the rational translations of dual-lattice shifts, uses the commutator to prove their finite integrality after scaling, and transports the theta average with its two opposite shifts. This supplies the standard-data expansion and the actual gauge inequality. The split-place proof matches the determinant and Frobenius factors to the unit-coset weights on both sides. Its integral chain transfer is shared with GAP-2; the marked gauge bound follows with the stated loss and gain.
