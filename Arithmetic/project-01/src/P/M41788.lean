import P.M45289
import P.M27228

set_option autoImplicit false

open MvPolynomial NumberField Module w341306 w341306.w618655

theorem w675311.E.w678560.w385087 {s N : ℕ} {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (g : Matrix (Fin N) (Fin N) A)
    (F : w675311.w572068 s N A) : w675311.w547636 (g.map ψ) (map ψ F) = map ψ (w675311.w547636 g F) := by
  unfold w675311.w547636
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, map_mul]
    simp only [map_mul, map_X, aeval_X, map_sum, map_C, Matrix.map_apply]

theorem w675311.E.w879235 : w675311.v119115 → w675311.E.w990209 → w675311.E.w123246 := by
  intro _ e
  obtain ⟨w905775, h4, w836303⟩ := e.w155424
  have w292559 := e.w382273
  have w283160 := e.w848280
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((w292559 _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((w292559 _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have w067778 : Computable fun σ => (σ + 1) ^ (σ * σ) := ((w292559 _ _).2 (ad i0 (cs 1)) (mu i0 i0)).2.2.1
  have mono : ∀ {L : Type} [Field L] {x : L} {H H' : ℝ}, H ≤ H' → v074912 H x → v074912 H' x := fun l h =>
    ⟨h.1.imp fun _ q => ⟨q.1, q.2.1.trans l, q.2.2⟩, fun i => (h.2 i).trans l⟩
  refine ⟨fun σ => w905775 σ * ((σ + 1) ^ (σ * σ) + 1) + 0 + 1 + (σ + 1) ^ (σ * σ),
    ad (ad (ad (mu h4 (ad w067778 (cs 1))) (cs 0)) (cs 1)) w067778, ?_⟩
  intro σ s N n d a b K _ _ F hσ _ _ k T p φ y τ H w875864 w334453 H0 ⟨g, g', gg, w412269, ac⟩ sz
  beta_reduce
  obtain ⟨L, _, _, ψ, u, fd, dl, rfl, rfl⟩ := w628885 φ gg fun i j => by
    obtain ⟨a, a0, v, z⟩ := w412269 i j
    choose P _ hP using v
    have q : ∀ k, φ (aeval y (P k)) = a k := fun k => (comp_aeval_apply y φ.toIntAlgHom (P k)).trans (hP k)
    exact ⟨fun k => aeval y (P k), fun o => a0 (_root_.funext fun k =>
      (q k).symm.trans ((congrArg φ (congrFun o k)).trans (map_zero φ))), by simpa only [q] using z⟩
  have := NumberField.of_module_finite K L
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have w706433 : N ≤ σ := by omega
  have w258383 : finrank ℚ L ≤ (σ + 1) ^ (σ * σ) * finrank ℚ K := by
    rw [← finrank_mul_finrank ℚ K L, mul_comm]
    exact Nat.mul_le_mul_right _ (dl.trans ((Nat.pow_le_pow_left (Nat.succ_le_succ w875864) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul w706433 w706433))))
  generalize (σ + 1) ^ (σ * σ) = m at w258383 ⊢
  have w702372 := (w283160 0 0 _ 0 0 H H r1 H0).1
  have s2 : ∀ i, v074912 (w236842 0 (finrank ℚ K) H) ((algebraMap K L ∘ τ) i) := fun i => mono w702372
    ⟨(sz i).1.imp fun c q => ⟨q.1, q.2.1, by
      have := q.2.2.algebraMap (B := L)
      rwa [map_mul, map_natCast] at this⟩, fun j => (sz i).2 (j.comp (algebraMap K L))⟩
  refine ⟨L, inferInstance, inferInstance, inferInstance, u, w258383.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), fun α => ?_⟩
  refine mono (((w283160 (w905775 σ) _ _ _ m H H r1 H0).2.2.2.2.2.2.1 w258383).1.trans
      ((w283160 _ _ _ _ 0 H H r1 H0).2.2.1 (Nat.le_add_right _ _) le_rfl le_rfl))
    (w836303 σ k w875864 p w334453 L _ _ _ (H0.trans w702372) s2 (((e.transfer _ L ℂ ψ 0 k 0 (algebraMap K L ∘ τ)).1 _).1 ?_))
  have q := ac α
  rw [← map_map, w675311.E.w678560.w385087, coeff_map] at q
  exact q
