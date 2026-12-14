import P.M75002
import P.M56490
import P.M67993
import P.M88707

set_option autoImplicit false
noncomputable section
namespace w837530.C.w831747
open Matrix MvPolynomial w581521 w581521.w234091.w544874 w175273 w175273.N w175273.w892357
open w810138 (w300491 w613553)

section
variable {σ m : Type} {a b : ℕ}
def w727035 (k : ℕ) (f : (σ → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ k ∧ ∀ w, eval w P = f w
def v139598 (k : ℕ) (M : (σ → ℂ) → Matrix m m ℂ) : Prop := ∀ i j, w727035 k (M · i j)
variable {f f' : (σ → ℂ) → ℂ} {M N : (σ → ℂ) → Matrix m m ℂ}
theorem w727035.c (c : ℂ) : w727035 a fun _ : σ → ℂ => c := ⟨C c, (totalDegree_C c).trans_le a.zero_le, fun _ => eval_C _⟩
theorem w727035.x (j : σ) : w727035 1 fun w => w j := ⟨MvPolynomial.X j, (totalDegree_X j).le, fun _ => eval_X _⟩
theorem w727035.up (h : w727035 a f) (l : a ≤ b) : w727035 b f := h.imp fun _ u => ⟨u.1.trans l, u.2⟩
theorem w727035.add (h : w727035 a f) (k : w727035 a f') : w727035 a fun w => f w + f' w :=
  let ⟨P, p, e⟩ := h; let ⟨Q, q, e'⟩ := k; ⟨P + Q, (totalDegree_add _ _).trans (max_le p q), fun w => by rw [map_add, e, e']⟩
theorem w727035.mul (h : w727035 a f) (k : w727035 b f') : w727035 (a + b) fun w => f w * f' w :=
  let ⟨P, p, e⟩ := h; let ⟨Q, q, e'⟩ := k; ⟨P * Q, (totalDegree_mul _ _).trans (add_le_add p q), fun w => by rw [map_mul, e, e']⟩
theorem w727035.v078602 {ι : Type} [Fintype ι] {g : ι → (σ → ℂ) → ℂ} (h : ∀ i, w727035 a (g i)) : w727035 a fun w => ∑ i, g i w := by
  choose P p e using h
  exact ⟨∑ i, P i, totalDegree_finsetSum_le fun i _ => p i, fun w => by simp only [map_sum, e]⟩
theorem w727035.v957874 [Fintype σ] (φ : (σ → ℂ) →ₗ[ℂ] ℂ) : w727035 1 φ := by
  classical
  exact (w727035.v078602 fun j => (w727035.x j).mul (w727035.c (a := 0) (φ fun k => if j = k then 1 else 0))).imp fun _ u =>
    ⟨u.1, fun w => (u.2 w).trans (φ.pi_apply_eq_sum_univ w).symm⟩
theorem v139598.c (A : Matrix m m ℂ) : v139598 0 fun _ : σ → ℂ => A := fun _ _ => w727035.c _
theorem v139598.t (h : v139598 a M) : v139598 a fun w => (M w)ᵀ := fun i j => h j i
theorem v139598.mul [Fintype m] (h : v139598 a M) (k : v139598 b N) : v139598 (a + b) fun w => M w * N w := fun i j => w727035.v078602 fun l => (h i l).mul (k l j)
variable {D : w063846}
theorem w665088 [Fintype σ] (Z : (σ → ℂ) →ₗ[ℂ] w295602 D.n ℂ) (z : w295602 D.n ℂ) : v139598 2 fun w => D.e2 (Z w - z) := by
  have h : v139598 1 fun w => w581521.ad D.L ℂ (Z w - z) := fun i j => ((w727035.v957874 (entryLinearMap ℂ ℂ i j ∘ₗ w747705.w447472 D.L ℂ ∘ₗ Z)).add
    (w727035.c (w581521.ad D.L ℂ (-z) i j))).imp fun _ u => ⟨u.1, fun w => (u.2 w).trans (by beta_reduce; rw [sub_eq_add_neg, w747705.w512220]; rfl)⟩
  simp only [w063846.e2, sq]
  exact fun i j => ((w727035.c _).add ((h i j).up one_le_two)).add ((w727035.c (a := 0) 2⁻¹).mul (h.mul h i j))
theorem w374330 {M : (σ → ℂ) → w427199 D.n ℂ} (z : w295602 D.n ℝ) (h : v139598 a M) : ∃ (ι : Type) (Q : ι → MvPolynomial σ ℂ), (∀ l, (Q l).totalDegree ≤ a) ∧
    ∀ w, (∀ l, eval w (Q l) = 0) ↔ D.w746031 (M w) z := by
  choose P p e using ((v139598.c (D.pm z)).mul h).mul (v139598.c (1 - D.pm z))
  choose P' p' e' using ((v139598.c (1 - D.v132842 z)).mul h).mul (v139598.c (D.v132842 z))
  refine ⟨Fin D.n × Fin D.n ⊕ Fin D.n × Fin D.n, Sum.elim (fun q => P q.1 q.2) fun q => P' q.1 q.2,
    Sum.rec (fun q => (p _ _).trans (by omega)) fun q => (p' _ _).trans (by omega), fun w => ?_⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, e, e']
  exact and_congr Matrix.ext_iff Matrix.ext_iff
end

theorem rel : w243048 := fun g r B μ => by
  have w109143 := w581521.L.w337615
  obtain ⟨ι, R, d, hR⟩ := w228282.w334846.w080310 (g + r) μ.1 μ.2 (w613553 (g + r) × w613553 (g + r))
  obtain ⟨n, ν⟩ := v885041 B.w979631
  obtain ⟨τ₀, t₀, -⟩ := B.w979631.2.2.2.2.1.2.2 (w581521.N.w082629.w253539 (D := B.w878712))
  have w253539 := w581521.N.w082629.w253539 (D := B.D)
  let T : (w529675 B r ⊕ w228282.v297605 (g + r) ⊕ Fin B.D.n → ℂ) →ₗ[ℂ] w300491 (g + r) :=
    ⟨⟨fun w => of fun i j => w (.inr (.inl (i, j))), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let Z := w900012 ℂ B.e ∘ₗ (n ∘ₗ w835565 ∘ₗ T).prod (LinearMap.funLeft ℂ ℂ fun i => Sum.inr (Sum.inr i))
  have p := w665088 Z (w426023 B.e (n τ₀) 0)
  have p' : v139598 1 fun w : w529675 B r ⊕ w228282.v297605 (g + r) ⊕ Fin B.D.n → ℂ => w951490 fun e => w (.inl e) := fun i j => w727035.x (Sum.inl (Sum.inr (i, j)))
  obtain ⟨ι', Q, q, hQ⟩ := w374330 (w426023 B.e (B.π τ₀) B.D.y₀) (((((v139598.c (w825663 B.E.L ℂ)⁻¹).mul p.t).mul (v139598.c (w825663 B.E.L ℂ))).mul p').mul p)
  refine ⟨ι ⊕ ι', Sum.elim (fun l => rename (Sum.map Sum.inl Sum.inl) (R l)) Q, Sum.rec (fun l => (totalDegree_rename_le _ _).trans
    ((d l).trans (by omega))) fun l => (q l).trans (by omega), fun v x m => Sum.forall.trans (and_congr
      (Iff.trans (forall_congr' fun l => ?_) (hR (fun e => v (.inl e)) x.1).1) ((hQ _).trans ?_))⟩
  · rw [Sum.elim_inl, eval_rename]
    exact Eq.congr_left (congrArg (eval · (R l)) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))
  have c := ((w581521.L.w172982 B.D).1 _ w253539).2 _ m.2
  have e : B.E.e2 (Z (Sum.elim v (v811181 x)) - w426023 B.e (n τ₀) 0) =
      w601501 ℂ B.e (B.w878712.e2 (n (w228282.v918804 x.1 - τ₀)), B.D.e2 (B.D.co B.D.y₀ x.2)) := by
    rw [← w205718 B.w938532, map_sub, ← sub_zero (B.D.co _ _), ← w155990]
    rfl
  have a := w911411 B.w938532 ((w109143 _).1 _ (ν.nil (w228282.v918804 x.1 - τ₀))) ((w109143 _).1 _ (((w109143 _).2.2 _ w253539).2.1 _ c.1))
  have t := (((w109143 _).2.2 _ ((w719340 B.w938532 _ _).2 ⟨ν.mem _ t₀, w253539⟩)).2.2.2 _ _ a (w813169 B.w938532 (ν.tr _ t₀ _ m.1.2) c.2.1)).2.2 (w951490 v)
  rw [inv_eq_right_inv (w581521.N.w593959.v579514 a), ← e] at t
  exact t.symm

end w837530.C.w831747
