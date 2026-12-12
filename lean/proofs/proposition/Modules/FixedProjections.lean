import Target

open scoped BigOperators Matrix ComplexOrder

namespace FixedProjections

variable {n : ℕ}
private abbrev SquareMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private theorem kraus_sandwich_zero {H : Type*} [Fintype H]
    (K : H → SquareMatrix n) (P Q : SquareMatrix n) (hPh : Pᴴ = P) (hQh : Qᴴ = Q) (hPP : P * P = P)
    (hQP : Q * P = 0) (hfix : (∑ h, K h * P * (K h)ᴴ) = P) (h : H) :
    Q * K h * P = 0 := by
  let Y (h : H) := Q * K h * P
  have hterm (h : H) : Y h * (Y h)ᴴ = Q * (K h * P * (K h)ᴴ) * Q := by
    simp only [Y, Matrix.conjTranspose_mul, hPh, hQh, Matrix.mul_assoc,
      ← Matrix.mul_assoc P P, hPP]
  have hsum : (∑ h, Y h * (Y h)ᴴ) = 0 := by
    simp only [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum, hfix, hQP, Matrix.zero_mul]
  have htr : (∑ h, (Y h * (Y h)ᴴ).trace) = 0 := by
    simpa only [Matrix.trace_sum, Matrix.trace_zero] using congrArg Matrix.trace hsum
  have hn (h : H) : 0 ≤ (Y h * (Y h)ᴴ).trace :=
    (Matrix.posSemidef_self_mul_conjTranspose _).trace_nonneg
  exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun h _ => hn h)).mp htr h (Finset.mem_univ h))

private theorem commute_of_fixed_projection {H : Type*} [Fintype H]
    (K : H → SquareMatrix n) (P : SquareMatrix n) (hPh : Pᴴ = P) (hPP : P * P = P)
    (hone : (∑ h, K h * (K h)ᴴ) = 1)
    (hfix : (∑ h, K h * P * (K h)ᴴ) = P) (h : H) :
    K h * P = P * K h := by
  let Q : SquareMatrix n := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_sub, hPh]
  have hQP : Q * P = 0 := by simp [Q, Matrix.sub_mul, hPP]
  have hPQ : P * Q = 0 := by simp [Q, Matrix.mul_sub, hPP]
  have hQQ : Q * Q = Q := by simp [Q, Matrix.mul_sub, hQP]
  have hQfix : (∑ h, K h * Q * (K h)ᴴ) = Q := by
    simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Finset.sum_sub_distrib, hone, hfix]
  have hPQsum : P + Q = 1 := add_sub_cancel P 1
  have hleft := kraus_sandwich_zero K P Q hPh hQh hPP hQP hfix h
  have hright := kraus_sandwich_zero K Q P hQh hPh hQQ hPQ hQfix h
  calc
    K h * P = (P + Q) * K h * P := by rw [hPQsum, Matrix.one_mul]
    _ = P * K h * P := by rw [Matrix.add_mul, Matrix.add_mul, hleft, add_zero]
    _ = P * K h * (P + Q) := by rw [Matrix.mul_add, hright, add_zero]
    _ = P * K h := by rw [hPQsum, Matrix.mul_one]

private def projection (v : Fin n → ℂ) : SquareMatrix n := Matrix.vecMulVec v (star v)

private theorem projection_hermitian (v : Fin n → ℂ) : (projection v)ᴴ = projection v := by
  ext i j
  simp [projection, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

private theorem projection_idempotent (v : Fin n → ℂ) (hv : dotProduct (star v) v = 1) :
    projection v * projection v = projection v := by
  simp only [projection, Matrix.vecMulVec_mul_vecMulVec, hv, one_smul]

private theorem projection_apply (v w : Fin n → ℂ) :
    projection v *ᵥ w = dotProduct (star v) w • v := by
  rw [projection, Matrix.vecMulVec_mulVec]
  ext i
  change v i * dotProduct (star v) w = dotProduct (star v) w * v i
  exact mul_comm _ _

private theorem aligned_eigenvalues {ι : Type} (v : ι → Fin n → ℂ) (M : SquareMatrix n)
    (hunit : ∀ a, dotProduct (star (v a)) (v a) = 1)
    (hcomm : ∀ a, M * projection (v a) = projection (v a) * M)
    (hgraph : (SimpleGraph.fromRel fun a b => dotProduct (star (v a)) (v b) ≠ 0).Connected)
    (hspan : Submodule.span ℂ (Set.range v) = ⊤) :
    ∃ c : ℂ, M = c • (1 : SquareMatrix n) := by
  let eigenvalue (a : ι) := dotProduct (star (v a)) (M *ᵥ v a)
  have hvec (a b : ι) := congrArg (fun N : SquareMatrix n => N *ᵥ v b) (hcomm a)
  have heig (a : ι) : M *ᵥ v a = eigenvalue a • v a := by
    simpa only [← Matrix.mulVec_mulVec, projection_apply, hunit a, one_smul, eigenvalue] using hvec a a
  have hsame (a b : ι) (hab : dotProduct (star (v a)) (v b) ≠ 0) : eigenvalue a = eigenvalue b := by
    have h := hvec a b
    simp only [← Matrix.mulVec_mulVec, projection_apply, Matrix.mulVec_smul, heig, smul_smul] at h
    have hscalar := congrArg (dotProduct (star (v a))) h
    simp only [dotProduct_smul, smul_eq_mul, hunit a, mul_one] at hscalar
    exact mul_left_cancel₀ hab (hscalar.trans (mul_comm _ _))
  have hedge (a b : ι)
      (h : (SimpleGraph.fromRel fun a b => dotProduct (star (v a)) (v b) ≠ 0).Adj a b) :
      eigenvalue a = eigenvalue b := by
    rcases (SimpleGraph.fromRel_adj _ _ _).mp h |>.2 with hab | hba
    · exact hsame a b hab
    · exact (hsame b a hba).symm
  obtain ⟨a₀⟩ := hgraph.nonempty
  have halign (a : ι) : eigenvalue a = eigenvalue a₀ := by
    obtain ⟨p⟩ := hgraph.preconnected a a₀
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hedge _ _ h).trans ih
  refine ⟨eigenvalue a₀, Matrix.mulVec_injective (funext fun x => ?_)⟩
  have hlinear : M.mulVecLin = ((eigenvalue a₀) • (1 : SquareMatrix n)).mulVecLin := by
    apply LinearMap.ext_on hspan
    rintro _ ⟨a, rfl⟩
    simp [heig a, halign a]
  exact congrArg (fun f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) => f x) hlinear

theorem map_identity {H : Type*} [Fintype H]
    (T : SquareMatrix n →ₗ[ℂ] SquareMatrix n) (K : H → SquareMatrix n)
    (hK : ∀ X, T X = ∑ h, K h * X * (K h)ᴴ)
    (hunital : T 1 = 1)
    (ι : Type) (v : ι → Fin n → ℂ)
    (hunit : ∀ a, dotProduct (star (v a)) (v a) = 1)
    (hfixed : ∀ a, T (Matrix.vecMulVec (v a) (star (v a))) = Matrix.vecMulVec (v a) (star (v a)))
    (hspan : Submodule.span ℂ (Set.range v) = ⊤)
    (hgraph : (SimpleGraph.fromRel fun a b => dotProduct (star (v a)) (v b) ≠ 0).Connected) :
    T = LinearMap.id := by
  have hone : (∑ h, K h * (K h)ᴴ) = 1 := by
    simpa only [hK, Matrix.mul_one] using hunital
  have hcomm (h : H) (a : ι) : K h * projection (v a) = projection (v a) * K h :=
    commute_of_fixed_projection K (projection (v a)) (projection_hermitian _)
      (projection_idempotent _ (hunit a)) hone (by simpa only [projection, hK] using hfixed a) h
  ext X : 1
  rw [LinearMap.id_apply, hK]
  have distribute (h : H) : K h * X * (K h)ᴴ = X * (K h * (K h)ᴴ) := by
    obtain ⟨c, hc⟩ := aligned_eigenvalues v (K h) hunit (hcomm h) hgraph hspan
    rw [← Matrix.mul_assoc, hc]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul]
  simp only [distribute, ← Matrix.mul_sum, hone, Matrix.mul_one]

end FixedProjections
