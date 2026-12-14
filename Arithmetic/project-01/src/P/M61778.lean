import P.M49330
import P.M52092
import P.M25111

namespace w595962

open private w676403 w084060 from P.M25111
open private w593503 from P.M46280

section
open Matrix w217432 w239205 w239205.T w123946 w242173.K w892023 w892023.J w892023.J.w672824 w357067 w357067.w664428
open w521204 (v381367 w757262 w582664 w937746)

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : w870640} {e : w340002 →+* ℂ} {C : Type} [AddCommGroup C]
  {j : V (Fin g) →+ C} {σ : RingAut ℂ} {φ : w217432.v050344 (e '' K) →* Module.End ℤ C}

private theorem w787080 (h : w950745 Ω j φ) (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (V (Fin g))) (u : V (Fin g) → w529675 (Fin g) 4 → ℂ),
      H.IsHermitian ∧ (∀ a b, B a b = (v229546 H (w443008 Ω a) (w443008 Ω b)).im) ∧ Continuous u ∧
      (∀ l, j l = 0 → ∀ a, u (a + l) =
        Complex.exp (Real.pi * (v229546 H (w443008 Ω a) (w443008 Ω l) + v229546 H (w443008 Ω l) (w443008 Ω l) / 2)) • u a) ∧
      (∀ a a', φ ⟨σ, v817048 hσ⟩ (j a) = j a' → ∃ c : ℂ, (fun b => σ (v821038 4 Ω a b)) = c • u a') ∧ w682678 j φ B σ := by
  classical
  obtain ⟨P, hP⟩ := h.sg.w867373
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : v885827 Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := w987175.w803498 (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (w502884 l) = 0 ↔ ‖P.symm (P (w502884 l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (v381367 g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (v381367 g i), map_smul, map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (w757262 i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    ((φ ⟨σ, v817048 hσ⟩).toAddMonoidHom.comp (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have w544947 {z a} : (z, a) ∈ G ↔ φ ⟨σ, v817048 hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : w217210 Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (w666731 h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (w666731 h hσ a).1.elim fun a' k => ⟨P a', w544947.2 (by rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [w544947, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [w544947, map_zero, map_zero, map_eq_zero_iff _ (inj _)]; rfl,
    fun x => (h.w499379 ⟨σ, v817048 hσ⟩ x).imp fun q k => k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, w589363, w087246, w105579, w358612⟩ := cg.w098123
  let A : LinearMap.BilinForm ℝ (V (Fin g)) := LinearMap.mk₂ ℝ (fun a b => (v229546 H (P a) (P b)).im)
    (fun _ _ _ => by simp [v229546, mulVec_add]) (fun _ _ _ => by simp [v229546, mulVec_smul])
    (fun _ _ _ => by simp [v229546]) fun _ _ _ => by simp [v229546]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := w105579 0 0 G.zero_mem
    exact (w993465 h.sg).ne 0 (funext fun b => by simpa [z] using congrFun hc b)
  have int : w672824.Int j A := fun a ha b hb => (w292459.v585129 w589363 lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, ϑ ∘ P, w589363.w735293, fun a b => hP ▸ rfl, w589363.diff.continuous.comp P.continuous,
    fun l hl a => (congrArg ϑ (map_add P a l)).trans (hP ▸ w087246 (P l) ⟨l, hl, rfl⟩ (P a)),
    fun a a' k => w105579 _ a (w544947.2 (by rw [P.symm_apply_apply, k])), w017650 hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := w358612 n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha => ⟨⟨v817048 hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

private theorem w780174 (h : w950745 Ω j φ) (hσ : ∀ z ∈ K, σ (e z) = e z) {w : V (Fin g) → w529675 (Fin g) 4 → ℂ}
    (hw : Continuous w) (period : ∀ l, j l = 0 → ∀ a, w (a + 4 • l) = ex (16 * sym a (4 • l)) • w a)
    (k : ∀ a a', φ ⟨σ, v817048 hσ⟩ (j a) = j a' → ∃ c : ℂ, (fun b => σ (v821038 4 Ω (4 • a) b)) = c • w (4 • a')) :
    w682678 j φ (w582664 g) σ := by
  obtain ⟨H, B, u, w735293, hB, hu, q₁, q₂, pair⟩ := w787080 h hσ
  obtain ⟨P, hP⟩ := h.sg.w867373
  obtain ⟨m, m₀, hm⟩ := h.ker.2
  have factor (a') : w a' ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ u a' = c • w a' := by
    obtain ⟨a', rfl⟩ : ∃ x, 4 • x = a' := ⟨_, w067903 four_ne_zero a'⟩
    obtain ⟨a, _, ha⟩ := (w666731 h hσ a').2
    obtain ⟨c, hc⟩ := k a a' ha
    obtain ⟨d, hd⟩ := q₂ (4 • a) (4 • a') (by rw [map_nsmul, map_nsmul, map_nsmul, ha])
    generalize 4 • a = a at hc hd
    have ne : (fun b => σ (v821038 4 Ω a b)) ≠ 0 := fun z =>
      h.sg.w937067 (by decide) four_ne_zero a (funext fun b => by simpa using congrFun z b)
    have d₀ := left_ne_zero_of_smul (hd ▸ ne)
    exact ⟨right_ne_zero_of_smul (hc ▸ ne), d⁻¹ * c, mul_ne_zero (inv_ne_zero d₀) (left_ne_zero_of_smul (hc ▸ ne)),
      by rw [mul_smul, ← hc, hd, inv_smul_smul₀ d₀]⟩
  choose ne c c₀ hc using factor
  let β (l a : V (Fin g)) : ℂ := Real.pi * (v229546 H (w443008 Ω a) (w443008 Ω l) + v229546 H (w443008 Ω l) (w443008 Ω l) / 2) -
    Real.pi * Complex.I * (16 * sym a l)
  have hβ (l) : Continuous (β l) := by
    simp only [β, sym, v229546, ← hP]
    fun_prop
  have mult {l} (hl : j l = 0) (a) : c (a + 4 • l) = Complex.exp (β (4 • l) a) * c a := by
    have e := hc (a + 4 • l)
    rw [q₁ _ (by rw [map_nsmul, hl, smul_zero]), period l hl, hc, smul_smul, smul_smul] at e
    rw [Complex.exp_sub, div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
    exact (smul_left_injective ℂ (ne _) e).symm
  refine w937746 (A := B) (A' := w582664 g) (mul_ne_zero four_ne_zero m₀) (fun i i' => ?_) ▸ pair
  have key := w676403 (w084060 hu hw ne hc) c₀ (hβ _) (hβ _) (mult (hm _ (w757262 i')))
    (mult (hm _ (w757262 i)))
  rw [mul_smul, mul_smul, hB]
  generalize 4 • m • v381367 g i = x at key
  generalize 4 • m • v381367 g i' = y at key
  have zero (a : V (Fin g)) : sym 0 a = 0 ∧ v229546 H (w443008 Ω 0) (w443008 Ω a) = 0 := ⟨by simp [sym], by simp [← hP, v229546]⟩
  simp only [β, zero, w561525.w129431 (a := y) (b := x), w987175.w814679 w735293 (w443008 Ω x) (w443008 Ω y)] at key
  replace key := congrArg Complex.im key
  refine mul_left_cancel₀ Real.pi_ne_zero ?_
  change _ = Real.pi * (16 * sym x y)
  simp at key
  linarith

end

open w242173.K Matrix w807688

variable {K : w870640} [NumberField K] {A B : w589644 K} {e : w340002 →+* ℂ} {g q k m m' : ℕ} {F : w683817 A e g}
  {F' : w683817 B e g} {Y : w051455 g q m (w300491 A (e.comp (algebraMap K w340002))) (v050344 (e '' K))}
  {Y' : w051455 g q m' (w300491 B (e.comp (algebraMap K w340002))) (v050344 (e '' K))}

theorem w683817.w528823.w374067 (h : F.w528823 Y) {N T E χ}
    (map : ∀ a, Y.cover.map a = F.exp (N *ᵥ w443008 Y.cover.Ω a)) (form : F.w232148 Y.cover.Ω N T E) (hχ : w063272 χ)
    (s : v419327 K) : w403993 (F.law s) (χ s) E E := by
  obtain ⟨⟨N', hN', map'⟩, mor⟩ := h
  have t : w357067.w664428.w062698 (w357067.w664428.w321856 A) Y.cover.Ω Y.cover.map := ⟨F.dim_eq, Y.cover.w499241,
    ⟨fun a z => w239205.T.w118873.2 (Y.cover.integral a z), q, Y.cover.ne_zero, fun l hl =>
      (w239205.T.w118873.1 hl).elim fun l' k => k ▸ Y.cover.exponent l'⟩, _, F.parameter, F.exp, N',
    ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩, hN', map'⟩
  obtain ⟨φ, ga, w624795, key⟩ := w917216 t
  obtain ⟨σ, hσ⟩ := w239205.T.w944604 e s.1
  have fix : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, s.2 z hz]
  choose L hL using fun b : w529675 (Fin g) 4 => Y.w175774.w489998 (t := v749107 b) fun y hy => by
    obtain ⟨l, rfl⟩ := Y.cover.integral y hy
    rw [w561525.w971033, smul_smul, w561525.w370283, w561525.w319795]
    generalize (w561525.up b).1 ⬝ᵥ l.2 - (w561525.up b).2 ⬝ᵥ l.1 = n
    exact ⟨4 * n, by push_cast; ring⟩
  have pair := w780174 ga fix (w := fun a b => ∑ i, σ (L b i) * Y.ψ i (4 • a))
    (continuous_pi fun b => continuous_finsetSum _ fun i _ => continuous_const.mul
      ((Y.w175774.isTheta i).1.v887515.comp (continuous_nsmul 4)))
    (fun l hl a => funext fun b => by
      rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← congrFun ((Y.w175774.isTheta i).2 l hl) (4 • a), v159054, ← mul_assoc (ex _), ← w561525.w958366,
        smul_add, smul_smul, w127752, w066929, w066929, w561525.w129431 (a := l),
        w561525.w001669 (t := 0) 0 (by push_cast; ring), w561525.w287139, one_mul]
      rfl)
    fun a a' ha => by
      obtain ⟨c, hc⟩ := Y.conjugate ⟨σ, w892023.J.w672824.v817048 fix⟩ a a' (.trans (w300491.ext ((mor _ _).trans (w624795 _ _).symm)) ha)
      refine ⟨c, funext fun b => ?_⟩
      rw [w242173.K.v821038, hL, Nat.cast_smul_eq_nsmul, smul_smul, smul_smul, dotProduct, map_sum, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, mul_left_comm]
        exact congrArg _ (hc i)
  refine w593503 fun n => (w231453 (T := T.toLinearMap) hχ hσ
    (fun x => (map _).trans (congrArg F.exp (form.linear x))) form.form (fun x y => ?_)
    (key σ ⟨s.1, s.2⟩ _ hσ pair) n).imp fun _ h => h.2
  rw [show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from ext fun a b => Int.cast_mul 16 (E a b), smul_mulVec,
    dotProduct_smul, ← form.form]
  rfl

end w595962
