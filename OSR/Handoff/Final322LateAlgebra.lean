module

public import OSR.Handoff.FinalSubst

@[expose] public section
namespace OSR.Final322Late

/-- Cancel the Möbius chart factors while keeping the integer powers of the two
original affine factors intact, including their permitted zero values. -/
theorem affinePowers (F J D H N Y : ℝ) (m q : ℤ) (d : D≠0) (k : H≠0) (eqN : H*D=N) :
    F^m*(J*D)^q*Y = N^(q+1)*J^q*
      (((F*H)^m*Y)*(H^(m+q+2))⁻¹)*(N*(D^2)⁻¹) := by
  rw [←eqN, zpow_add_one₀ (mul_ne_zero k d), zpow_add₀ k, zpow_add₀ k]
  simp only [mul_zpow,zpow_ofNat]
  field_simp [d,k,zpow_ne_zero m k,zpow_ne_zero q k]

end OSR.Final322Late
