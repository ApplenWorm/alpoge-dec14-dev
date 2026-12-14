import P.M86899
import P.M22744
import P.M95177

set_option autoImplicit false
noncomputable section
namespace w258468.w301416
open MvPolynomial IntermediateField w848704 Set
open w803620.v893965 (v468098 v566686)
open w803620.w975758 (w861963 w102101 w224796 w203500 w403479 w281881 w501896)
variable {k : Type} [Field k] {N : ℕ}

theorem w499190 {K : Type} [Field K] [Algebra k K] {δ δ' : ℕ} (h : δ ≤ δ') (c : v752461 δ k K) : v752461 δ' k K := by
  obtain ⟨n, z, D, m, g, h1, h2, h3, h4, h5⟩ := c
  exact ⟨n, z, D, m, g, h1, h2, h3, h4.trans h, h5⟩

theorem v758983 {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} {L : Type} [Field L] [Algebra k L] {ξ : Fin N → L} {a : Fin δ → MvPolynomial (Fin N) k}
    {b : MvPolynomial (Fin N) k} {W : IntermediateField k L} (h1 : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) (h2 : ∀ i, (a i).totalDegree ≤ δ')
    (h3 : b.totalDegree ≤ δ') (h4 : W = adjoin k (range fun i => aeval ξ (a i) / aeval ξ b)) (h5 : W ≠ ⊥) (w911673 : v752461 δ' k W) : w685947 δ' X := by
  refine ⟨L, inferInstance, inferInstance, ξ, fun i => if q : i.1 < δ then a ⟨i, q⟩ else 0, b, W, h1, fun i => ?_, h3, h4.trans (le_antisymm ?_ ?_), h5, w911673⟩
  · by_cases q : i.1 < δ
    · simpa only [q, dite_true] using h2 _
    · simp [q]
  · refine adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨⟨i, i.2.trans_le h⟩, ?_⟩)
    simp only [i.2, dite_true]
  · refine adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_)
    by_cases q : i.1 < δ
    · simp only [q, dite_true]
      exact subset_adjoin k _ ⟨⟨i, q⟩, rfl⟩
    · simp only [q, dite_false, map_zero, zero_div]
      exact zero_mem _

theorem v202846 {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : w685947 δ X) : w685947 δ' X := by
  obtain ⟨L, _, _, ξ, a, b, W, h1, h2, h3, h4, h5, w911673⟩ := c
  exact v758983 h h1 (fun i => (h2 i).trans h) (h3.trans h) h4 h5 (w499190 h w911673)

theorem v777704 {σ : ℕ} {s : ℕ → ℕ} (s0 : ∀ δ, δ ≤ s δ) {D : ℕ → Set (Fin N → k) → Prop} {K : Set k}
    (st : ∀ δ, σ ≤ δ → ∀ X : Set (Fin N → k), v468098 δ X → ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ s δ ∧ ⋃₀ 𝒵 = X ∧
      ∀ Z ∈ 𝒵, w508020 X Z ∧ ∃ e, σ ≤ e ∧ e ≤ s δ ∧ v468098 e Z ∧ (D e Z → v820467 (s δ) K Z)) (n : ℕ) :
    ∀ δ, σ ≤ δ → ∀ X : Set (Fin N → k), v468098 δ X → (∀ Z, w508020 X Z → (N : ℕ∞) < (w861963 Z).height + n) →
      ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ ((s^[n] δ + 1) ^ n : ℕ) ∧ v566686 K X ⊆ ⋃₀ 𝒵 ∧
        ∀ Z ∈ 𝒵, w508020 X Z ∧ ∃ e, σ ≤ e ∧ e ≤ s^[n] δ ∧ v468098 e Z ∧ ¬ D e Z := by
  induction n with
  | zero =>
    intro δ l X c h
    obtain ⟨𝒵, -, h2, h3⟩ := st δ l X c
    refine ⟨∅, by simp, fun x hx => ?_, fun Z w512847 => w512847.elim⟩
    obtain ⟨Z, w512847, -⟩ := h2.ge hx.1
    refine ((h Z (h3 Z w512847).1).not_ge ?_).elim
    simpa using w203500 (h3 Z w512847).1
  | succ n ih =>
    intro δ l X c h
    have h₃ := ih (s δ) (l.trans (s0 δ))
    have le : s δ ≤ s^[n] (s δ) := Function.id_le_iterate_of_id_le s0 n (s δ)
    rw [Function.iterate_succ_apply]
    generalize s^[n] (s δ) = M at h₃ le ⊢
    obtain ⟨𝒵, w617143, w020316, w209388⟩ := st δ l X c
    have : ∀ Z ∈ 𝒵, ∃ 𝒴 : Set (Set (Fin N → k)), 𝒴.encard ≤ ((M + 1) ^ n : ℕ) ∧ v566686 K Z ⊆ ⋃₀ 𝒴 ∧
        ∀ Y ∈ 𝒴, w508020 X Y ∧ ∃ e, σ ≤ e ∧ e ≤ M ∧ v468098 e Y ∧ ¬ D e Y := fun Z w512847 => by
      obtain ⟨iZ, e, e1, e2, w519884, t⟩ := w209388 Z w512847
      by_cases q : D e Z
      · obtain ⟨P, p1, ⟨x, hx, p2⟩, w042049⟩ := t q
        obtain ⟨𝒴, w223984, y2, w501625⟩ := h₃ {x ∈ Z | eval x P = 0} (by
          obtain ⟨T, hT, rfl⟩ := w519884
          refine ⟨insert P T, forall_mem_insert.2 ⟨p1, fun A hA => (hT A hA).trans e2⟩, Set.ext fun y => ?_⟩
          exact and_comm.trans (forall_mem_insert (P := fun A => eval y A = 0)).symm) fun Y iY => by
            have := w224796 iZ
            have := w224796 iY
            have lt : w861963 Z < w861963 Y := ⟨fun A hA => w102101.2 fun y hy => w102101.1 hA y (w403479 iY hy).1,
              fun le => p2 (w102101.1 (le (w102101.2 fun y hy => (w403479 iY hy).2)) x hx)⟩
            refine (h Z iZ).trans_le ?_
            rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
            exact add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime lt) le_rfl
        refine ⟨𝒴, w223984, fun y hy => y2 ⟨⟨hy.1, w042049 y hy⟩, hy.2⟩, fun Y hY => ?_⟩
        obtain ⟨iY, e, he, w681963, w234395, w370372⟩ := w501625 Y hY
        refine ⟨⟨?_, iY.2⟩, e, he, w681963, w234395, w370372⟩
        obtain ⟨T, -, hT⟩ := w234395
        exact ⟨T, Set.ext fun y => ⟨fun hy => ⟨w403479 iZ (w403479 iY hy).1, hT.le hy⟩, fun hy => hT.ge hy.2⟩⟩
      · refine ⟨{Z}, by rw [encard_singleton]; exact Nat.one_le_cast.2 (Nat.one_le_pow _ _ M.succ_pos), fun y hy => ⟨Z, rfl, hy.1⟩, ?_⟩
        rintro _ rfl
        exact ⟨iZ, e, e1, e2.trans le, w519884, q⟩
    choose! f f1 f2 w207706 using this
    refine ⟨⋃ Z ∈ 𝒵, f Z, (w501896 (finite_of_encard_le_coe w617143) f _ f1).trans ?_, fun x hx => ?_, fun Y hY => ?_⟩
    · refine (mul_le_mul' w617143 le_rfl).trans ?_
      rw [← Nat.cast_mul, pow_succ']
      exact Nat.cast_le.2 (Nat.mul_le_mul_right _ (le.trans M.le_succ))
    · obtain ⟨Z, w512847, w526532⟩ := w020316.ge hx.1
      obtain ⟨Y, hY, w848998⟩ := f2 Z w512847 ⟨w526532, hx.2⟩
      exact ⟨Y, mem_biUnion w512847 hY, w848998⟩
    · obtain ⟨Z, w512847, hY⟩ := mem_iUnion₂.1 hY
      exact w207706 Z w512847 Y hY

theorem w606573 {s : ℕ → ℕ} (c : Computable s) : Computable fun σ => s^[σ + 1] σ :=
  (Computable.nat_rec (h := fun (_ : ℕ) (p : ℕ × ℕ) => s p.2) Computable.succ Computable.id
    (c.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun σ => by
    have : ∀ n : ℕ, Nat.rec (motive := fun _ => ℕ) σ (fun _ ih => s ih) n = s^[n] σ := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => exact (congrArg s ih).trans (Function.iterate_succ_apply' s n σ).symm
    exact this (σ + 1)

theorem w903260 (w292559 : w341306.w618655.w087046) (cmp : w258468.w720146) (w317477 : v419420) {μ : ℕ → ℕ} (w125023 : Computable μ) : w096640 fun σ B K X =>
    ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ v566686 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, w508020 X Z ∧ ∃ e, σ ≤ e ∧ e ≤ B ∧ v468098 e Z ∧ ¬ w685947 (μ e) Z := by
  obtain ⟨c, cc, hc⟩ := cmp
  obtain ⟨G, cG, hG⟩ := w317477
  have c1 : Computable fun δ => δ + c δ := ((w292559 id c).2 Computable.id cc).1
  have c2 : Computable fun δ => δ + c δ + μ (δ + c δ) := ((w292559 _ fun δ => μ (δ + c δ)).2 c1 (w125023.comp c1)).1
  have w915672 : Computable fun δ => δ + c δ + G (δ + c δ + μ (δ + c δ)) := ((w292559 _ fun δ => G (δ + c δ + μ (δ + c δ))).2 c1 (cG.comp c2)).1
  obtain ⟨s, cs, hs⟩ : ∃ s : ℕ → ℕ, Computable s ∧ ∀ δ, s δ = δ + c δ + G (δ + c δ + μ (δ + c δ)) := ⟨_, w915672, fun _ => rfl⟩
  refine ⟨fun σ => (s^[σ + 1] σ + 1) ^ (σ + 1), ((w292559 (fun σ => s^[σ + 1] σ + 1) fun σ => σ + 1).2 (Computable.succ.comp (w606573 cs)) Computable.succ).2.2.1,
    fun k _ _ _ σ N l t ht K hK X w766565 => ?_⟩
  obtain ⟨𝒵, w617143, w020316, w209388⟩ := v777704 (σ := σ) (s := s) (fun δ => by rw [hs]; omega) (D := fun e Z => w685947 (μ e) Z) (K := (K : Set k)) (fun δ d Y w234395 => by
    obtain ⟨𝒴, w223984, y2, w501625⟩ := hc δ k N (l.trans d) Y w234395
    refine ⟨𝒴, w223984.trans (Nat.cast_le.2 (by rw [hs]; omega)), y2, fun Z m => ⟨(w501625 Z m).1, δ + c δ, by omega, by rw [hs]; omega,
      w281881 (by omega) (w501625 Z m).2, fun q => ?_⟩⟩
    obtain ⟨P, p, r⟩ := hG k (δ + c δ + μ (δ + c δ)) N (by omega) t ht K (hK.trans (Nat.cast_le.2 (by omega))) Z
      (w281881 (by omega) (w501625 Z m).2) (v202846 (by omega) q)
    exact ⟨P, p.trans (by rw [hs]; omega), r⟩) (σ + 1) σ le_rfl X w766565 fun Z _ => (Nat.cast_lt.2 (Nat.lt_succ_of_le l)).trans_le le_add_self
  refine ⟨𝒵, w617143, w020316, fun Z m => ⟨(w209388 Z m).1, ?_⟩⟩
  obtain ⟨e, e1, e2, w694113⟩ := (w209388 Z m).2
  exact ⟨e, e1, (e2.trans (Nat.le_succ _)).trans (Nat.le_self_pow σ.succ_ne_zero _), w694113⟩

theorem w511153 (w292559 : w341306.w618655.w087046) : w258468.w696546 := by
  intro cmp w317477
  refine ⟨fun μ w125023 => ?_, ?_⟩
  · obtain ⟨G, cG, h⟩ := w903260 w292559 cmp w317477 w125023
    refine ⟨G, cG, fun k _ _ _ σ N l t ht K hK X w766565 => ?_⟩
    obtain ⟨𝒵, w617143, w020316, w209388⟩ := h k σ N l t ht K hK X w766565
    exact ⟨𝒵, w617143, w020316, fun Z m => ⟨(w209388 Z m).1, (w209388 Z m).2.imp fun _ q => q.2⟩⟩
  obtain ⟨G, cG, h⟩ := w903260 w292559 cmp w317477 Computable.id
  refine ⟨G, cG, fun k _ _ _ σ N l t ht K hK X w766565 hg => ?_⟩
  obtain ⟨𝒵, hc, hu, hz⟩ := h k σ N l t ht K hK X w766565
  refine (w803620.w254386.w361913 𝒵 _ hu fun Z w512847 => ?_).trans hc
  obtain ⟨iZ, e, e1, -, -, hd⟩ := hz Z w512847
  obtain ⟨L, _, _, ξ, hξ⟩ := w803620.w254386.gen Z iZ.2.1 iZ.2.2
  have hb : adjoin k (range ξ) = ⊥ := by
    by_contra hb
    refine hd (v758983 (δ' := e) (l.trans e1) (a := MvPolynomial.X) (b := 1) hξ (fun i => ?_) ?_ ?_ hb
      (w499190 e1 (hg L ξ fun P hP => (hξ P).2 fun x hx => hP x (w403479 iZ hx))))
    · rw [totalDegree_X]
      exact i.pos.trans_le (l.trans e1)
    · rw [totalDegree_one]
      exact Nat.zero_le _
    · simp only [aeval_X, map_one, div_one]
  intro x hx y hy
  funext i
  have hi : ξ i ∈ (⊥ : IntermediateField k L) := hb ▸ subset_adjoin k _ (mem_range_self i)
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hi
  have h0 := (hξ (MvPolynomial.X i - C c)).1 (by rw [map_sub, aeval_X, aeval_C, hc, sub_self])
  have h1 := h0 x hx
  have h2 := h0 y hy
  rw [map_sub, eval_X, eval_C, sub_eq_zero] at h1 h2
  rw [h1, h2]

end w258468.w301416
