import Target

open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace KrausOperators

private theorem kraus_single {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (i j a b : Fin n) :
    (K * Matrix.single i j (1 : ℂ) * Kᴴ : Matrix (Fin n) (Fin n) ℂ) a b =
      K a i * star (K b j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne (c := 1) i j a k hk K, zero_mul]
  · simp

private theorem choi_pos {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hT : IsCP T) :
    (Matrix.of fun (p q : Fin n × Fin n) =>
      T (Matrix.single p.1 q.1 1) p.2 q.2).PosSemidef := by
  let u : Fin n × Fin n → ℂ := fun p => if p.1 = p.2 then 1 else 0
  let X := Matrix.vecMulVec u (star u)
  have hX : X.PosSemidef := Matrix.posSemidef_vecMulVec_self_star u
  have hblock (i j : Fin n) :
      (Matrix.of fun (a b : Fin n) => X (i, a) (j, b)) = Matrix.single i j 1 := by
    ext a b
    simp only [X, Matrix.of_apply, Matrix.vecMulVec_apply, u, Pi.star_apply, Matrix.single_apply]
    by_cases ha : i = a <;> by_cases hb : j = b <;> simp [ha, hb]
  simpa only [hblock] using hT n X hX

theorem exists_kraus {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hT : IsCP T) :
    ∃ K : (Fin n × Fin n) → Matrix (Fin n) (Fin n) ℂ,
      ∀ X, T X = ∑ h, K h * X * (K h)ᴴ := by
  classical
  let J := Matrix.of fun (p q : Fin n × Fin n) => T (Matrix.single p.1 q.1 1) p.2 q.2
  have hJ : J.PosSemidef := choi_pos T hT
  let S := CFC.sqrt J
  have hS : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg J)).1
  have hfactor : S * Sᴴ = J := by
    rw [hS.eq]
    exact CFC.sqrt_mul_sqrt_self J hJ.nonneg
  let K (h : Fin n × Fin n) := Matrix.of fun (a i : Fin n) => S (i, a) h
  have hsingle (i j : Fin n) :
      T (Matrix.single i j 1) = ∑ h, K h * Matrix.single i j 1 * (K h)ᴴ := by
    ext a b
    have hentry := congrArg (fun M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ =>
      M (i, a) (j, b)) hfactor
    simp only [Matrix.sum_apply, kraus_single, K, Matrix.of_apply]
    simpa only [J, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using hentry.symm
  refine ⟨K, fun X => ?_⟩
  have hscaled (i j : Fin n) :
      T (Matrix.single i j (X i j)) = ∑ h, K h * Matrix.single i j (X i j) * (K h)ᴴ := by
    have hs : X i j • Matrix.single i j (1 : ℂ) = Matrix.single i j (X i j) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [← hs, map_smul, hsingle, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro h _
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  calc
    T X = T (∑ i, ∑ j, Matrix.single i j (X i j)) :=
      congrArg T (Matrix.matrix_eq_sum_single X)
    _ = ∑ h, K h * X * (K h)ᴴ := by
      simp only [map_sum, hscaled]
      calc
        _ = ∑ i, ∑ h, ∑ j, K h * Matrix.single i j (X i j) * (K h)ᴴ :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ h, ∑ i, ∑ j, K h * Matrix.single i j (X i j) * (K h)ᴴ :=
          Finset.sum_comm
        _ = _ := by
          simp only [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.matrix_eq_sum_single X]

end KrausOperators
