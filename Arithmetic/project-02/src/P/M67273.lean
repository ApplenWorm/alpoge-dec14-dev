import P.M33326
import P.M24306
import P.M44130
import P.M84457
import P.M59292
import P.M67294

open w403962 w403962.v724242 w403962.v050459 w403962.v227629
namespace w595962

open Matrix Module NumberField IntermediateField

private theorem w774113 {κ : Type} [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ)
    (E : Matrix κ κ ℤ) :
    ∃ t, w687449 j E t := by
  obtain ⟨s, hs⟩ : (w731685 j).toAddSubgroup.toIntSubmodule.FG := IsNoetherian.noetherian _
  refine ⟨s.sup fun T => (v553761 E T).toNat, fun T hT => ⟨1, one_ne_zero, ?_⟩⟩
  rw [one_smul]
  refine AddSubgroup.closure_mono (h := s) (fun S hS => ?_) ?_
  · exact ⟨hs.le (Submodule.subset_span hS), (Int.self_le_toNat _).trans
      (Nat.cast_le.2 (Finset.le_sup (f := fun T => (v553761 E T).toNat) hS))⟩
  · rw [← Submodule.span_int_eq_addSubgroupClosure, hs]
    exact hT

theorem w888338 {K : w158202} [NumberField K] (A : w440208 K) : w702416 A :=
    fun e g F => by
  obtain rfl := F.dim_eq
  obtain ⟨n, good⟩ := (w143598 K A).1
  obtain ⟨Ω, fac, -⟩ :=
    w821443 (finrank ℚ K + w752377 A) (n + finrank ℚ K + (discr K).natAbs) K A _ _
    _ _
    le_self_add le_add_self ⟨by omega, le_add_self⟩ (fun w E l => good w E (by omega)) F.w930496
  obtain ⟨j, w443008, pr⟩ := w974556 fac.1
  obtain ⟨t, span⟩ := w774113 j (-J _ ℤ)
  replace span :=
    span.mono (le_self_add
    (b := Fintype.card (Fin (8 * w752377 A) ⊕ Fin (8 * w752377 A))))
  obtain ⟨H, -, f⟩ := v259879
  obtain ⟨I, -, i⟩ := w814164 w447356
  obtain ⟨χ, hχ⟩ := (w700985 K).1
  obtain ⟨d, d₀, dual⟩ : ∃ d, 0 < d ∧ w071226 F.complex d := ⟨_, Nat.factorial_pos _,
    w957564.w923518 fac F.w154870 F.kernel w443008 (v431334.w923518 pr le_add_self span)⟩
  obtain ⟨k, k₀, E, hE⟩ : ∃ k, 0 < k ∧ ∃ E, w223412 F.complex E k := ⟨_, by positivity,
    w705118.w027430 (fac.w306530 w443008 (Nat.factorial_ne_zero _)
      (f _ j _ _ le_add_self pr span)) (Nat.factorial_ne_zero _) F.w154870 F.kernel⟩
  obtain ⟨E', w745764, inv⟩ :=
    i _ _ F.complex F.law χ E (d + k + Fintype.card (v589840 (w752377 A))) le_add_self
    (dual.v873494 (Nat.dvd_factorial d₀ (by omega))) (hE.v873494 (Nat.dvd_factorial k₀ (by omega)))
    (w800117 K A e _ F χ hχ E _ hE) fun s a ha => (w842965 K A A e _ F F a ha).1 s
  exact ⟨_, F.w575774 hχ w745764 (Nat.factorial_ne_zero _) inv⟩

private theorem w988441 {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ →
    ℕ} (hn : Computable n)
    (hf : Computable₂ f) : Computable fun a => ∑ i ∈ Finset.range (n a), f a i :=
  (w470174.w233243 (w470174.w223731
    (w470174.w580405 hn) hf)).of_eq fun a => by
    induction n a <;> simp [List.range_succ, Finset.sum_range_succ, *]

theorem w475071 {M : ℕ → ℕ} {C : ℕ → ℕ →
    ℕ} (hM : Computable M) (hC : Computable₂ C) :
    Computable (w863521 M C) := by
  have p : Computable w401342 := by
    unfold w401342
    fun_prop
  have n : Computable fun b : ℕ => 32 * b + 1 := by fun_prop
  have d : Computable w814108.w032286 := by
    unfold w814108.w032286
    fun_prop
  have D := d.comp (w470174.w760388 p (w988441 n (hM.comp .snd).to₂))
  have q : Computable fun x : ℕ × ℕ => M x.2 ^ x.2 :=
    w470174.w366488 (hM.comp .snd) .snd
  exact w470174.w760388 D (w988441 n (w470174.w760388
    (w470174.w912365 (w470174.w912365 q q)
    (w470174.w912365 q q))
    (w988441 (w470174.w760388 (D.comp .fst) (.const 1))
      (hC.comp (w470174.w028404 .fst) .snd).to₂)).to₂)

end w595962
