import Mathlib
import P.M82902

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace w581521.v169275
open w581521.w397618 w581521.w397618.w534253

variable {κ : Type} [Field κ]

theorem w408117 {M : Type} [CommMonoid M] (a b : M) (h : a * b = 1) : IsUnit a :=
  ⟨⟨a, b, h, by rw [mul_comm]; exact h⟩, rfl⟩

def w617128 (B : Subring κ) (P : Ideal B) (hP : P.IsPrime) : Subring κ where
  carrier := {q | ∃ s : B, s ∉ P ∧ q * s ∈ B}
  mul_mem' := by
    rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
    refine ⟨s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
    have e : a * b * ((s * t : B) : κ) = (a * s) * (b * t) := by push_cast; ring
    rw [e]; exact B.mul_mem ha hb
  one_mem' := ⟨1, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simpa using B.one_mem⟩
  add_mem' := by
    rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
    refine ⟨s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
    have e : (a + b) * ((s * t : B) : κ) = (a * s) * t + (b * t) * s := by push_cast; ring
    rw [e]; exact B.add_mem (B.mul_mem ha t.2) (B.mul_mem hb s.2)
  zero_mem' := ⟨1, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simpa using B.zero_mem⟩
  neg_mem' := by
    rintro a ⟨s, hs, ha⟩
    exact ⟨s, hs, by rw [neg_mul]; exact B.neg_mem ha⟩

section
variable {B : Subring κ} {P : Ideal B} {hP : P.IsPrime}

theorem w456171 {q : κ} : q ∈ w617128 B P hP ↔ ∃ s : B, s ∉ P ∧ q * s ∈ B := Iff.rfl

theorem w748399 {s : B} (hs : s ∉ P) : (s : κ) ≠ 0 := by
  intro h; apply hs; have : s = 0 := Subtype.ext h; rw [this]; exact P.zero_mem

theorem w282560 : B ≤ w617128 B P hP := fun q hq =>
  ⟨1, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simpa using hq⟩

theorem w264973 {s : B} (hs : s ∉ P) : (s : κ)⁻¹ ∈ w617128 B P hP :=
  ⟨s, hs, by rw [inv_mul_cancel₀ (w748399 hs)]; exact B.one_mem⟩

theorem w782900 (q : w617128 B P hP) : IsUnit q ↔ (q : κ) ≠ 0 ∧ (q : κ)⁻¹ ∈ w617128 B P hP := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ((u : w617128 B P hP) : κ) * ((↑u⁻¹ : w617128 B P hP) : κ) = 1 := by
      first
        | (rw [← Subring.coe_mul, u.mul_inv, Subring.coe_one])
        | exact_mod_cast congrArg Subtype.val u.mul_inv
    refine ⟨left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact (↑u⁻¹ : w617128 B P hP).2
  · rintro ⟨h0, hi⟩
    exact w408117 q ⟨_, hi⟩ (Subtype.ext (by
      show (q : κ) * (q : κ)⁻¹ = 1
      exact mul_inv_cancel₀ h0))

theorem w697025 : IsLocalRing (w617128 B P hP) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun q => ?_
  obtain ⟨s, hs, hq⟩ := w456171.1 q.2
  by_cases hc : (⟨_, hq⟩ : B) ∈ P
  · right
    rw [w782900]
    have w890153 : (s - ⟨_, hq⟩ : B) ∉ P := fun h => hs (by simpa using P.add_mem h hc)
    have e : ((1 - q : w617128 B P hP) : κ) * s = ((s - ⟨_, hq⟩ : B) : κ) := by
      push_cast; ring
    have h0 : ((1 - q : w617128 B P hP) : κ) ≠ 0 := by
      intro h; rw [h, zero_mul] at e; exact w748399 w890153 e.symm
    refine ⟨h0, s - ⟨_, hq⟩, w890153, ?_⟩
    rw [← e, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]; exact s.2
  · left
    rw [w782900]
    have h0 : (q : κ) ≠ 0 := by
      intro h; apply hc; have : (⟨_, hq⟩ : B) = 0 := Subtype.ext (by simp [h])
      rw [this]; exact P.zero_mem
    refine ⟨h0, ⟨_, hq⟩, hc, ?_⟩
    show (q : κ)⁻¹ * ((q : κ) * s) ∈ B
    rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]; exact s.2

theorem w873161 [IsNoetherianRing B] : IsNoetherianRing (w617128 B P hP) := by
  refine ⟨fun J => ?_⟩
  let i : B →+* w617128 B P hP := Subring.inclusion w282560
  have w513829 : J = Ideal.map i (Ideal.comap i J) := by
    refine le_antisymm (fun q hq => ?_) Ideal.map_comap_le
    obtain ⟨s, hs, hqs⟩ := w456171.1 q.2
    have hc : (⟨_, hqs⟩ : B) ∈ Ideal.comap i J := by
      rw [Ideal.mem_comap]
      have : i ⟨_, hqs⟩ = q * i s := Subtype.ext rfl
      rw [this]; exact Ideal.mul_mem_right _ J hq
    have : q = i ⟨_, hqs⟩ * ⟨_, w264973 hs⟩ := Subtype.ext (by
      show (q : κ) = (q : κ) * s * (s : κ)⁻¹
      rw [mul_assoc, mul_inv_cancel₀ (w748399 hs), mul_one])
    rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem i hc)
  rw [w513829]; exact Ideal.FG.map (IsNoetherian.noetherian (Ideal.comap i J)) i
end

theorem w836368 {B : Type} [CommRing B] (Y W r : B) :
    r ∈ (⊥ : Submodule B (B ⧸ Ideal.span {Y})).colon {Submodule.Quotient.mk W} ↔ ∃ c : B, c * Y = r * W := by
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    smul_eq_mul, Ideal.mem_span_singleton']

theorem w351300 (B : Subring κ) [IsNoetherianRing B] (hic : ∀ q : κ, IsIntegral B q → q ∈ B)
    (hfr : ∀ q : κ, ∃ a ∈ B, ∃ c ∈ B, q = a / c) (b : κ)
    (hb : ∀ O : ValuationSubring κ, (∀ q ∈ B, q ∈ O) → (∀ q ∈ O, ∃ t ∈ B, O.valuation t = 1 ∧ q * t ∈ B) → b ∈ O) :
    b ∈ B := by
  by_contra w224255
  obtain ⟨x, hx, y, hy, rfl⟩ := hfr b
  have hy0 : y ≠ 0 := by rintro rfl; apply w224255; rw [div_zero]; exact B.zero_mem
  set X : B := ⟨x, hx⟩
  set Y : B := ⟨y, hy⟩
  have hX : (Submodule.Quotient.mk X : B ⧸ Ideal.span {Y}) ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton'] at h
    obtain ⟨c, hc⟩ := h
    apply w224255
    have e : x / y = c := by
      rw [div_eq_iff hy0]; exact (congrArg Subtype.val hc).symm.trans (by push_cast; rfl)
    rw [e]; exact c.2
  obtain ⟨P, hPa, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing B _ hX
  obtain ⟨hPp, w476996, hPz⟩ := isAssociatedPrime_iff.1 hPa
  obtain ⟨Z, rfl⟩ := Submodule.Quotient.mk_surjective _ w476996
  have hP : ∀ r : B, r ∈ P ↔ ∃ c : B, (c : κ) * y = r * Z := by
    intro r; rw [hPz, w836368]
    constructor
    · rintro ⟨c, hc⟩; exact ⟨c, congrArg Subtype.val hc⟩
    · rintro ⟨c, hc⟩; exact ⟨c, Subtype.ext (by push_cast; exact hc)⟩
  have w940141 : ∀ s : B, (∃ c : B, (c : κ) * y = s * x) → s ∈ P := by
    rintro s ⟨c, hc⟩; apply hle; rw [w836368]; exact ⟨c, Subtype.ext (by push_cast; exact hc)⟩
  have h1P : (1 : B) ∉ P := (Ideal.ne_top_iff_one P).1 hPp.ne_top
  have w019127 : (Z : κ) ≠ 0 := by
    intro h; apply h1P; rw [hP]; exact ⟨0, by simp [h]⟩
  have w498202 : Y ∈ P := (hP Y).2 ⟨Z, by ring⟩
  by_cases w869464 : ∃ p ∈ P, ∃ c : B, (c : κ) * y = p * Z ∧ c ∉ P
  · obtain ⟨p, hp, c, hcp, hc⟩ := w869464
    haveI : IsLocalRing (w617128 B P hPp) := w697025
    haveI : IsNoetherianRing (w617128 B P hPp) := w873161
    have hπ : y / Z ∈ w617128 B P hPp := ⟨c, hc, by
      have e : y / Z * c = p := by field_simp; linear_combination hcp
      rw [e]; exact p.2⟩
    have hβ : Z / y ∉ w617128 B P hPp := by
      rintro ⟨s, hs, hm⟩
      apply hs; rw [hP]; refine ⟨⟨_, hm⟩, ?_⟩
      show Z / y * s * y = s * Z
      field_simp
    let π : w617128 B P hPp := ⟨y / Z, hπ⟩
    have w544724 : ¬ IsUnit π := by
      rw [w782900]; rintro ⟨-, h⟩; apply hβ
      have e : ((π : w617128 B P hPp) : κ)⁻¹ = Z / y := by show (y / Z)⁻¹ = Z / y; rw [inv_div]
      rw [← e]; exact h
    have w452736 : π ≠ 0 := by
      intro h; have := congrArg Subtype.val h
      change y / Z = 0 at this
      exact div_ne_zero hy0 w019127 this
    have w581550 : ¬ IsField (w617128 B P hPp) := by
      intro hf; obtain ⟨w, hw⟩ := hf.mul_inv_cancel w452736; exact w544724 (w408117 _ _ hw)
    have w300189 : Submodule.IsPrincipal (IsLocalRing.maximalIdeal (w617128 B P hPp)) := by
      refine ⟨⟨π, le_antisymm (fun q hq => ?_) ?_⟩⟩
      · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hq
        obtain ⟨s, hs, hqs⟩ := w456171.1 q.2
        have hC : (⟨_, hqs⟩ : B) ∈ P := by
          by_contra hC
          apply hq; rw [w782900]
          have h0 : (q : κ) ≠ 0 := by
            intro h; apply hC; have : (⟨_, hqs⟩ : B) = 0 := Subtype.ext (by simp [h])
            rw [this]; exact P.zero_mem
          refine ⟨h0, ⟨_, hqs⟩, hC, ?_⟩
          show (q : κ)⁻¹ * ((q : κ) * s) ∈ B
          rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]; exact s.2
        obtain ⟨c₂, hc₂⟩ := (hP _).1 hC
        have w744670 : (q : κ) * (Z / y) ∈ w617128 B P hPp := ⟨s, hs, by
          have e : (q : κ) * (Z / y) * s = c₂ := by
            field_simp; linear_combination (-1 : κ) * hc₂
          rw [e]; exact c₂.2⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨⟨_, w744670⟩, Subtype.ext ?_⟩
        show (q : κ) * (Z / y) * (y / Z) = q
        field_simp
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact (IsLocalRing.mem_maximalIdeal _).2 w544724
    have key := (IsDiscreteValuationRing.TFAE (w617128 B P hPp) w581550).out 5 2 (by rfl) (by rfl)
    have w012822 : ValuationRing (w617128 B P hPp) := key.1 w300189
    have w107972 : ∀ q : κ, q ∈ w617128 B P hPp ∨ q⁻¹ ∈ w617128 B P hPp := by
      intro q
      obtain ⟨a, ha, d, hd, rfl⟩ := hfr q
      by_cases ha0 : a = 0
      · left; rw [ha0, zero_div]; exact Subring.zero_mem _
      by_cases w579870 : d = 0
      · left; rw [w579870, div_zero]; exact Subring.zero_mem _
      obtain ⟨w, hw | hw⟩ := PreValuationRing.cond (⟨a, w282560 ha⟩ : w617128 B P hPp) ⟨d, w282560 hd⟩
      · right
        have e : (a / d)⁻¹ = w := by
          have := congrArg Subtype.val hw
          change a * (w : κ) = d at this
          rw [inv_div, div_eq_iff ha0, ← this]; ring
        rw [e]; exact w.2
      · left
        have e : a / d = w := by
          have := congrArg Subtype.val hw
          change d * (w : κ) = a at this
          rw [div_eq_iff w579870, ← this]; ring
        rw [e]; exact w.2
    let O : ValuationSubring κ := { w617128 B P hPp with mem_or_inv_mem' := w107972 }
    have w594065 : ∀ q ∈ B, q ∈ O := fun q hq => show q ∈ w617128 B P hPp from w282560 hq
    have w087399 : ∀ q ∈ O, ∃ t ∈ B, O.valuation t = 1 ∧ q * t ∈ B := by
      intro q hq
      obtain ⟨t, ht, hqt⟩ := (w456171 (B := B) (P := P) (hP := hPp)).1 hq
      have w686547 : (t : κ) ∈ O := show (t : κ) ∈ w617128 B P hPp from w282560 t.2
      have w969376 : (t : κ)⁻¹ ∈ O := show (t : κ)⁻¹ ∈ w617128 B P hPp from w264973 ht
      have hu : IsUnit (⟨t, w686547⟩ : O) :=
        w408117 _ ⟨(t : κ)⁻¹, w969376⟩ (Subtype.ext (by
          show (t : κ) * (t : κ)⁻¹ = 1
          exact mul_inv_cancel₀ (w748399 ht)))
      have w573381 : O.valuation (t : κ) = 1 := (O.valuation_eq_one_iff ⟨t, w686547⟩).1 hu
      exact ⟨t, t.2, w573381, hqt⟩
    have hbO := hb O w594065 w087399
    obtain ⟨s, hs, hm⟩ := (w456171 (B := B) (P := P) (hP := hPp)).1 hbO
    exact hs (w940141 s ⟨⟨_, hm⟩, by show x / y * s * y = s * x; field_simp⟩)
  · simp only [not_exists, not_and, not_not] at w869464
    let N : Submodule B κ := Submodule.map (Algebra.linearMap B κ) P
    have w595136 : N ≠ ⊥ := by
      intro h
      have : (y : κ) ∈ N := Submodule.mem_map_of_mem (f := Algebra.linearMap B κ) w498202
      rw [h, Submodule.mem_bot] at this; exact hy0 this
    have w936655 : N.FG := Submodule.FG.map (Algebra.linearMap B κ) (IsNoetherian.noetherian P)
    have hint : IsIntegral B (Z / y : κ) := by
      refine isIntegral_of_smul_mem_submodule N w595136 w936655 _ fun n hn => ?_
      obtain ⟨p, hp, rfl⟩ := (Submodule.mem_map (f := Algebra.linearMap B κ)).1 hn
      obtain ⟨c, hc⟩ := (hP p).1 hp
      have w860387 := w869464 p hp c hc
      have e : (Z / y : κ) • (Algebra.linearMap B κ p) = Algebra.linearMap B κ c := by
        show Z / y * p = c
        field_simp; linear_combination (-1 : κ) * hc
      rw [e]; exact Submodule.mem_map_of_mem (f := Algebra.linearMap B κ) w860387
    have hmem := hic _ hint
    apply h1P; rw [hP]; refine ⟨⟨_, hmem⟩, ?_⟩
    show Z / y * y = 1 * Z
    field_simp

def w202520 {A : Type} [CommRing A] (r : A →+* κ) (h : A) : Subring κ where
  carrier := {q | ∃ N : ℕ, ∃ a, r h ^ N * q = r a}
  mul_mem' := by
    rintro p q ⟨N, a, ha⟩ ⟨M, b, hb⟩
    exact ⟨N + M, a * b, by rw [map_mul, ← ha, ← hb]; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro p q ⟨N, a, ha⟩ ⟨M, b, hb⟩
    exact ⟨N + M, h ^ M * a + h ^ N * b, by rw [map_add, map_mul, map_mul, map_pow, map_pow, ← ha, ← hb]; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro q ⟨N, a, ha⟩
    exact ⟨N, -a, by rw [map_neg, ← ha]; ring⟩

theorem w670027 {A : Type} [CommRing A] (r : A →+* κ) (h : A)
    (hn : r h ≠ 0 → IsNoetherianRing (w202520 r h))
    (hic : r h ≠ 0 → ∀ q : κ, IsIntegral (w202520 r h) q → q ∈ w202520 r h)
    (hfr : ∀ b : κ, ∃ a a', b = r a / r a') (b : κ)
    (hb : ∀ O : ValuationSubring κ, (∀ a, r a ∈ O) → O.valuation (r h) = 1 →
      (∀ y ∈ O, ∃ a a', O.valuation (r a') = 1 ∧ y * r a' = r a) → b ∈ O) :
    ∃ (N : ℕ) (a : A), r h ^ (N + 1) * b = r a := by
  by_cases hu : r h = 0
  · exact ⟨0, 0, by simp [hu]⟩
  haveI := hn hu
  have w526737 : ∀ a, r a ∈ w202520 r h := fun a => ⟨0, a, by simp⟩
  have hinv : (r h)⁻¹ ∈ w202520 r h := ⟨1, 1, by rw [pow_one, mul_inv_cancel₀ hu, map_one]⟩
  have w511102 : ∀ q : κ, ∃ a ∈ w202520 r h, ∃ c ∈ w202520 r h, q = a / c := by
    intro q; obtain ⟨a, a', rfl⟩ := hfr q; exact ⟨_, w526737 a, _, w526737 a', rfl⟩
  obtain ⟨N, a, ha⟩ := w351300 (w202520 r h) (hic hu) w511102 b (fun O h1 h2 => by
    have hu1 : r h ∈ O := h1 _ (w526737 h)
    have hu2 : (r h)⁻¹ ∈ O := h1 _ hinv
    have hv1 : O.valuation (r h) = 1 := (O.valuation_eq_one_iff ⟨r h, hu1⟩).1
      (w408117 _ ⟨(r h)⁻¹, hu2⟩ (Subtype.ext (by
        show r h * (r h)⁻¹ = 1
        exact mul_inv_cancel₀ hu)))
    refine hb O (fun a => h1 _ (w526737 a)) hv1 fun y hy => ?_
    obtain ⟨t, ⟨N, a', ha'⟩, w573381, ⟨M, a'', ha''⟩⟩ := h2 y hy
    refine ⟨h ^ N * a'', a' * h ^ M, ?_, ?_⟩
    · rw [map_mul, map_pow, ← ha']
      simp [Valuation.map_mul, Valuation.map_pow, w573381, hv1]
    · rw [map_mul, map_mul, map_pow, map_pow, ← ha', ← ha'']; ring)
  exact ⟨N, h * a, by rw [map_mul, ← ha]; ring⟩

theorem w335307 {R : Type} [CommRing R] (C : Subring R) {ι : Type} [Finite ι] (z : ι → R)
    (r : Subring.closure ((C : Set R) ∪ Set.range z) →+* κ) (h : Subring.closure ((C : Set R) ∪ Set.range z))
    (hu : r h ≠ 0)
    (w291879 : ∀ a : Subring.closure ((C : Set R) ∪ Set.range z), a.1 ∈ C → r a ≠ 0 →
      ∃ a' : Subring.closure ((C : Set R) ∪ Set.range z), a'.1 ∈ C ∧ r a * r a' = 1) :
    IsNoetherianRing (w202520 r h) := by
  let S0 : Subring κ := (C.comap (Subring.closure ((C : Set R) ∪ Set.range z)).subtype).map r
  have hS0 : ∀ x ∈ S0, x⁻¹ ∈ S0 := by
    rintro x ⟨a, ha, rfl⟩
    by_cases h0 : r a = 0
    · rw [h0, inv_zero]; exact S0.zero_mem
    obtain ⟨a', ha', he⟩ := w291879 a ha h0
    exact ⟨a', ha', eq_inv_of_mul_eq_one_right he⟩
  let w450000 : Subfield κ := { toSubring := S0, inv_mem' := hS0 }
  let s : Set κ := insert (r h)⁻¹ (Set.range fun i => r ⟨z i, Subring.subset_closure (Or.inr ⟨i, rfl⟩)⟩)
  have hs : s.Finite := (Set.finite_range _).insert _
  let w890982 : Subalgebra w450000 κ := { w202520 r h with
    algebraMap_mem' := fun x => by
      obtain ⟨a, -, ha⟩ := x.2
      exact ⟨0, a, by rw [pow_zero, one_mul]; exact ha.symm⟩ }
  have key : (Algebra.adjoin w450000 s).toSubring = w202520 r h := by
    refine le_antisymm (fun q hq => ?_) (fun q hq => ?_)
    · have hsub : s ⊆ w890982 := by
        rw [Set.insert_subset_iff]
        refine ⟨⟨1, 1, by rw [pow_one, mul_inv_cancel₀ hu, map_one]⟩, ?_⟩
        rintro _ ⟨i, rfl⟩
        exact ⟨0, _, by rw [pow_zero, one_mul]⟩
      exact Algebra.adjoin_le hsub hq
    · obtain ⟨N, a, ha⟩ := hq
      have hT : ∀ a : Subring.closure ((C : Set R) ∪ Set.range z), r a ∈ Algebra.adjoin w450000 s := by
        let T : Subring (Subring.closure ((C : Set R) ∪ Set.range z)) := (Algebra.adjoin w450000 s).toSubring.comap r
        have hG : ((C : Set R) ∪ Set.range z) ⊆ T.map (Subring.closure ((C : Set R) ∪ Set.range z)).subtype := by
          intro x hx
          refine ⟨⟨x, Subring.subset_closure hx⟩, ?_, rfl⟩
          rcases hx with hx | ⟨i, rfl⟩
          · exact Subalgebra.algebraMap_mem (Algebra.adjoin w450000 s)
              (⟨r ⟨x, Subring.subset_closure (Or.inl hx)⟩, ⟨x, Subring.subset_closure (Or.inl hx)⟩, hx, rfl⟩ : w450000)
          · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
        intro a
        obtain ⟨a', ha', he⟩ := (Subring.closure_le.2 hG) a.2
        have : a' = a := Subtype.ext he
        rw [← this]; exact ha'
      have e : q = ((r h)⁻¹) ^ N * r a := by
        rw [← ha, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu, one_pow, one_mul]
      rw [e]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _)) _) (hT a)
  have hfg : (Algebra.adjoin w450000 s).FG := by
    have := Subalgebra.fg_adjoin_finset (R := w450000) hs.toFinset
    rwa [Set.Finite.coe_toFinset] at this
  haveI : Algebra.FiniteType w450000 (Algebra.adjoin w450000 s) := (Subalgebra.fg_iff_finiteType _).1 hfg
  haveI : IsNoetherianRing (Algebra.adjoin w450000 s) := Algebra.FiniteType.isNoetherianRing w450000 _
  haveI : IsNoetherianRing (Algebra.adjoin w450000 s).toSubring := ‹IsNoetherianRing (Algebra.adjoin w450000 s)›
  exact isNoetherianRing_of_ringEquiv (Algebra.adjoin w450000 s).toSubring (RingEquiv.subringCongr key)

open scoped TensorProduct in
theorem w751597 (R S : Type) [CommRing R] [CommRing S] [IsDomain R] [IsIntegrallyClosed R] [IsDomain S]
    [Algebra R S] [Algebra.Etale R S] : IsIntegrallyClosed S := by
  let K := FractionRing R
  let M : Submonoid S := Algebra.algebraMapSubmonoid S (nonZeroDivisors R)
  haveI hloc : IsLocalization M (S ⊗[R] K) := inferInstance
  have hM : M ≤ nonZeroDivisors S := by
    rintro _ ⟨a, ha, rfl⟩
    apply mem_nonZeroDivisors_of_ne_zero
    intro h0
    have hreg : IsSMulRegular S a :=
      Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero (nonZeroDivisors.ne_zero ha))
    apply one_ne_zero (α := S)
    apply hreg
    show a • (1 : S) = a • (0 : S)
    rw [Algebra.smul_def, h0, zero_mul, smul_zero]
  haveI : IsDomain (S ⊗[R] K) := IsLocalization.isDomain_of_le_nonZeroDivisors (S ⊗[R] K) hM
  let e := (Algebra.TensorProduct.comm R S K).toRingEquiv
  haveI : IsDomain (K ⊗[R] S) := e.symm.injective.isDomain _
  haveI : Module.Finite K (K ⊗[R] S) := Algebra.FormallyUnramified.finite_of_free K (K ⊗[R] S)
  have hT' : IsField (K ⊗[R] S) := isField_of_isIntegral_of_isField' (R := K) (Field.toIsField K)
  have hT : IsField (S ⊗[R] K) := MulEquiv.isField hT' e.toMulEquiv
  letI : Field (S ⊗[R] K) := hT.toField
  haveI : FaithfulSMul S (S ⊗[R] K) :=
    (faithfulSMul_iff_algebraMap_injective S (S ⊗[R] K)).2 (IsLocalization.injective (S ⊗[R] K) hM)
  haveI : IsFractionRing S (S ⊗[R] K) := IsFractionRing.of_field S (S ⊗[R] K) fun z => by
    obtain ⟨⟨x, s⟩, hs⟩ := IsLocalization.surj M z
    refine ⟨x, s, ?_⟩
    have hs0 : algebraMap S (S ⊗[R] K) s ≠ 0 := IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors _ hM (hM s.2)
    rw [eq_div_iff hs0]; exact hs
  have key : ∀ w : S ⊗[R] integralClosure R K, ∃ y : S,
      ((TensorProduct.toIntegralClosure R S K w : integralClosure S (S ⊗[R] K)) : S ⊗[R] K) =
        algebraMap S (S ⊗[R] K) y := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul s c =>
      obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R) (K := K)).1 c.2
      refine ⟨a • s, ?_⟩
      show s ⊗ₜ[R] (c : K) = (a • s) ⊗ₜ[R] (1 : K)
      rw [← ha, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add w₁ w₂ h₁ h₂ =>
      obtain ⟨y₁, hy₁⟩ := h₁; obtain ⟨y₂, hy₂⟩ := h₂
      exact ⟨y₁ + y₂, by rw [map_add, Subalgebra.coe_add, hy₁, hy₂, map_add]⟩
  refine (isIntegrallyClosed_iff (S ⊗[R] K)).2 fun {x} hx => ?_
  obtain ⟨w, hw⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := S) (B := K)).2 ⟨x, hx⟩
  obtain ⟨y, hy⟩ := key w
  exact ⟨y, by rw [← hy, hw]⟩

open scoped TensorProduct in
theorem w588475 {O A : Type} [CommRing O] [CommRing A] {ι : Type} [Finite ι] (incl : O →+* A) (y : ι → A)
    (r : A →+* κ) (h : A) (hu : r h ≠ 0)
    (het : ((algebraMap A (Localization.Away h)).comp (MvPolynomial.eval₂Hom incl y)).Etale)
    (w441061 : ∀ a, r a = 0 → a ∈ Ideal.map incl (RingHom.ker (r.comp incl)))
    (w291879 : ∀ o, r (incl o) ≠ 0 → ∃ o', r (incl o) * r (incl o') = 1)
    (hfr : ∀ b : κ, ∃ a a', b = r a / r a') :
    ∀ q : κ, IsIntegral (w202520 r h) q → q ∈ w202520 r h := by
  classical
  let f : MvPolynomial ι O →+* Localization.Away h :=
    (algebraMap A (Localization.Away h)).comp (MvPolynomial.eval₂Hom incl y)
  letI : Algebra (MvPolynomial ι O) (Localization.Away h) := f.toAlgebra
  haveI : Algebra.Etale (MvPolynomial ι O) (Localization.Away h) := het
  let 𝔪 : Ideal O := RingHom.ker (r.comp incl)
  have w861729 : IsField (O ⧸ 𝔪) := by
    refine ⟨⟨0, 1, fun w254759 => ?_⟩, mul_comm, fun {a} ha => ?_⟩
    · have : (1 : O) ∈ 𝔪 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]; exact w254759.symm
      rw [RingHom.mem_ker, map_one] at this; exact one_ne_zero this
    · obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective a
      have ho : r (incl o) ≠ 0 := by
        intro h0; apply ha; rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker]; exact h0
      obtain ⟨o', ho'⟩ := w291879 o ho
      refine ⟨Ideal.Quotient.mk 𝔪 o', ?_⟩
      rw [← map_mul, ← map_one (Ideal.Quotient.mk 𝔪), Ideal.Quotient.eq, RingHom.mem_ker]
      simp [ho']
  haveI hmax : 𝔪.IsMaximal := Ideal.Quotient.maximal_of_isField 𝔪 w861729
  letI : Field (O ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let I₀ : Ideal (MvPolynomial ι O) := Ideal.map MvPolynomial.C 𝔪
  let e₁ := MvPolynomial.quotientEquivQuotientMvPolynomial (σ := ι) 𝔪
  haveI : IsDomain (MvPolynomial ι O ⧸ I₀) := e₁.symm.toRingEquiv.injective.isDomain (e₁.symm.toRingEquiv.toRingHom)
  haveI : UniqueFactorizationMonoid (MvPolynomial ι O ⧸ I₀) :=
    e₁.toRingEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  let ψ : Localization.Away h →+* κ := IsLocalization.Away.lift h (isUnit_iff_ne_zero.2 hu)
  have hψ : ∀ (a : A) (N : ℕ), ψ (IsLocalization.mk' (Localization.Away h) a
      (⟨h ^ N, N, rfl⟩ : Submonoid.powers h)) * r h ^ N = r a := by
    intro a N
    rw [← map_pow, ← IsLocalization.Away.lift_eq (S := Localization.Away h) h (isUnit_iff_ne_zero.2 hu) (h ^ N), ← map_mul,
      IsLocalization.mk'_spec, IsLocalization.Away.lift_eq (S := Localization.Away h)]
  have hfC : ∀ o, f (MvPolynomial.C o) = algebraMap A (Localization.Away h) (incl o) := by
    intro o; simp [f]
  have w140761 : RingHom.ker ψ = Ideal.map (algebraMap (MvPolynomial ι O) (Localization.Away h)) I₀ := by
    refine le_antisymm (fun s hs => ?_) ?_
    · obtain ⟨a, ⟨_, N, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers h) s
      have hra : r a = 0 := by
        rw [← hψ a N, RingHom.mem_ker.1 hs, zero_mul]
      have ha := w441061 a hra
      have w428092 : Ideal.map (algebraMap A (Localization.Away h)) (Ideal.map incl 𝔪) ≤
          Ideal.map (algebraMap (MvPolynomial ι O) (Localization.Away h)) I₀ := by
        rw [Ideal.map_map, Ideal.map_map]
        apply le_of_eq; congr 1
        exact RingHom.ext fun o => (hfC o).symm
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ (w428092 (Ideal.mem_map_of_mem _ ha))
    · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro o ho
      rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.mem_ker]
      show ψ (f (MvPolynomial.C o)) = 0
      rw [hfC, IsLocalization.Away.lift_eq (S := Localization.Away h)]
      exact ho
  have hrange : ψ.range = w202520 r h := by
    refine le_antisymm ?_ (fun q hq => ?_)
    · rintro _ ⟨s, rfl⟩
      obtain ⟨a, ⟨_, N, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers h) s
      exact ⟨N, a, by rw [mul_comm]; exact hψ a N⟩
    · obtain ⟨N, a, ha⟩ := hq
      refine ⟨IsLocalization.mk' (Localization.Away h) a (⟨h ^ N, N, rfl⟩ : Submonoid.powers h), ?_⟩
      have h1 := hψ a N
      rw [← ha, mul_comm (r h ^ N)] at h1
      exact mul_right_cancel₀ (pow_ne_zero _ hu) h1
  let e : (MvPolynomial ι O ⧸ I₀) ⊗[MvPolynomial ι O] Localization.Away h ≃+* w202520 r h :=
    (Algebra.TensorProduct.comm (MvPolynomial ι O) _ _).toRingEquiv.trans
      (((Algebra.TensorProduct.quotIdealMapEquivTensorQuot (Localization.Away h) I₀).symm.toRingEquiv.trans
        (Ideal.quotEquivOfEq w140761.symm)).trans
        ((RingHom.quotientKerEquivRange ψ).trans (RingEquiv.subringCongr hrange)))
  letI : Algebra (MvPolynomial ι O ⧸ I₀) (w202520 r h) :=
    (e.toRingHom.comp (algebraMap (MvPolynomial ι O ⧸ I₀) _)).toAlgebra
  haveI : Algebra.Etale (MvPolynomial ι O ⧸ I₀) (w202520 r h) :=
    Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := e) fun x => rfl)
  haveI : IsIntegrallyClosed (w202520 r h) := w751597 (MvPolynomial ι O ⧸ I₀) (w202520 r h)
  haveI : FaithfulSMul (w202520 r h) κ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  haveI : IsFractionRing (w202520 r h) κ := IsFractionRing.of_field _ κ fun z => by
    obtain ⟨a, a', rfl⟩ := hfr z
    exact ⟨⟨r a, 0, a, by simp⟩, ⟨r a', 0, a', by simp⟩, rfl⟩
  intro q hq
  obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := w202520 r h) (K := κ)).1 hq
  rw [← hw]; exact w.2

theorem w146197 {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ}
    (hr : ∀ a, r a = 0 ↔ a ∈ m.v657442 V ⊤) (a : m.A V ⊤) (ha : a.1 ∈ T.w220534 V ⊤) (hra : r a ≠ 0) :
    ∃ a' : m.A V ⊤, a'.1 ∈ T.w220534 V ⊤ ∧ r a * r a' = 1 := by
  obtain ⟨b, hb, hab⟩ := ha
  have w632953 : ((b : w340002) : ℂ) ∈ V := hb.1
  have w573381 : V.valuation ((b : w340002) : ℂ) = 1 := by
    by_contra w713276
    have hlt : V.valuation ((b : w340002) : ℂ) < 1 := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 w632953) w713276
    apply hra; rw [hr]
    exact Ideal.subset_span ⟨b, hlt, hab.symm⟩
  have w055743 : b ≠ 0 := by
    rintro rfl; simp at w573381
  have hiV : ((b⁻¹ : w340002) : ℂ) ∈ V := by
    rw [← V.valuation_le_one_iff]
    have e : ((b⁻¹ : w340002) : ℂ) = ((b : w340002) : ℂ)⁻¹ := by simp
    rw [e, map_inv₀, w573381, inv_one]
  have hmem : algebraMap w340002 T.R b⁻¹ ∈ T.w220534 V ⊤ := ⟨b⁻¹, ⟨hiV, by simp⟩, rfl⟩
  refine ⟨⟨_, Subring.subset_closure (Or.inl hmem)⟩, hmem, ?_⟩
  rw [← map_mul]
  have e : a * ⟨_, Subring.subset_closure (Or.inl hmem)⟩ = 1 := Subtype.ext (by
    show a.1 * algebraMap w340002 T.R b⁻¹ = 1
    rw [← hab, ← map_mul, mul_inv_cancel₀ w055743, map_one])
  rw [e, map_one]

def w002209 : Prop := w914087 fun _ m _ V _ κ _ _ _ r _ => ∀ c ∈ m.χ, ∀ I (h : m.A V ⊤), h.1 = v674267 m c I → r h ≠ 0 →
  ∀ q : κ, IsIntegral (w202520 r h) q → q ∈ w202520 r h

theorem w287713 (H : w002209) : w876214 := by
  intro T m m' V p κ κ' _ _ r r' hG hG' hR hR' c hc I h hh b hb
  exact w670027 r h (fun hu => w335307 (T.w220534 V ⊤) m.z r h hu (w146197 hR.1))
    (H T m m' V p κ κ' r r' hG hG' hR hR' c hc I h hh) hR.2 b hb

theorem w970959 : w002209 := by
  intro T m m' V p κ κ' _ _ r r' hG hG' hR hR' c hc I h w502788 hu
  obtain ⟨-, K, π, s, -, w864562⟩ := hG
  have l : T.w220534 V ⊤ ≤ m.A V ⊤ := fun x hx => Subring.subset_closure (Or.inl hx)
  have het := w864562.w368920 ⊤ le_top c hc I h l (fun b => w470140 m V (I b)) (by rw [w502788]; rfl) (fun b => rfl)
  refine w588475 (Subring.inclusion l) (fun b => w470140 m V (I b)) r h hu het ?_ ?_ hR.2
  · intro a ha
    have w217862 : a ∈ m.v657442 V ⊤ := (hR.1 a).1 ha
    refine (Ideal.span_le.2 ?_) w217862
    rintro g ⟨b, hb, hgb⟩
    have w632953 : ((b : w340002) : ℂ) ∈ V := (V.valuation_le_one_iff _).1 hb.le
    have hmem : algebraMap w340002 T.R b ∈ T.w220534 V ⊤ := ⟨b, ⟨w632953, by simp⟩, rfl⟩
    have hg : g = Subring.inclusion l ⟨_, hmem⟩ := Subtype.ext hgb
    have hg0 : r g = 0 := (hR.1 g).2 (Ideal.subset_span ⟨b, hb, hgb⟩)
    show g ∈ Ideal.map (Subring.inclusion l) (RingHom.ker (r.comp (Subring.inclusion l)))
    rw [hg]
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker, RingHom.comp_apply, ← hg]
    exact hg0
  · intro o ho
    obtain ⟨a', ha', he⟩ := w146197 hR.1 (Subring.inclusion l o) o.2 ho
    have e : Subring.inclusion l ⟨a'.1, ha'⟩ = a' := Subtype.ext rfl
    exact ⟨⟨a'.1, ha'⟩, by rw [e]; exact he⟩

theorem w108230 : w876214 := w287713 w970959

end w581521.v169275
