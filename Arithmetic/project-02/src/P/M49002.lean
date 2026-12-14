import P.M49963
import P.M76739

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace w332113

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
  [Algebra Ω F] [Algebra F K]

variable (L Ω F) in
def P (D : v445937 K) : Prop :=
  ∃ (l : List F) (R : Finset F), w345138 Ω l ∧ w534867 R ∧ w694117 L Ω (w709880 K l) (D + v510590 K R)

theorem w898385 {S T : Finset F} (h : w534867 S) : w534867 (S ∪ T) :=
  let ⟨s, hs, h0⟩ := h
  ⟨s, Finset.mem_union_left _ hs, h0⟩

theorem w460353 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ} (h1 : a ≤ b)
    (h2 : b ≤ c) :
    max (max a b) c * max (max (a * b) (b * c)) (c * a) = max a b * max b c * max c a := by
  have e1 : max a b = b := max_eq_right h1
  have e2 : max b c = c := max_eq_right h2
  have w694113 : max c a = c := max_eq_left (h1.trans h2)
  have w033666 : max (a * b) (b * c) = b * c :=
    max_eq_right (by rw [mul_comm b c]; exact mul_le_mul_left (h1.trans h2) b)
  have w574061 : max (b * c) (c * a) = b * c :=
    max_eq_left (by rw [mul_comm b c]; exact mul_le_mul_right h1 c)
  rw [e1, e2, w694113, w033666, w574061]
  exact mul_comm _ _

theorem w881442 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (x y z : Γ) :
    max (max x y) z * max (max (x * y) (y * z)) (z * x) = max x y * max y z * max z x := by
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
    rcases le_total x z with h3 | h3
  all_goals first
    | exact w460353 (a := x) (b := y) (c := z) (by assumption) (by assumption)
    | (have h := w460353 (a := x) (b := z) (c := y) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)
    | (have h := w460353 (a := y) (b := x) (c := z) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)
    | (have h := w460353 (a := y) (b := z) (c := x) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)
    | (have h := w460353 (a := z) (b := x) (c := y) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)
    | (have h := w460353 (a := z) (b := y) (c := x) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)

theorem w304660 (V : ValuationSubring K) (X Y : K) (e : Y = X - 1) :
    max (V.valuation X) (V.valuation Y) = max 1 (V.valuation X) := by
  subst e
  apply le_antisymm
  · refine max_le (le_max_right _ _) ?_
    have := V.valuation.map_sub X 1
    rw [map_one] at this
    exact this.trans (max_comm _ _).le
  · refine max_le ?_ (le_max_left _ _)
    have := V.valuation.map_sub X (X - 1)
    rwa [sub_sub_cancel, map_one] at this

theorem w255530 (V : ValuationSubring K) (X Y : K) (e : Y = X - 1) :
    max 1 (V.valuation Y) = max 1 (V.valuation X) := by
  subst e
  apply le_antisymm
  · refine max_le (le_max_left _ _) ?_
    have := V.valuation.map_sub X 1
    rw [map_one] at this
    exact this.trans (max_comm _ _).le
  · refine max_le (le_max_left _ _) ?_
    have := V.valuation.map_add (X - 1) 1
    rw [sub_add_cancel, map_one] at this
    exact this.trans (max_comm _ _).le

section Closed

variable [IsAlgClosed K]

theorem P.congr {D D' : v445937 K} (h : P L Ω F D) (e : w694117 L Ω D D') : P L Ω F D' := by
  obtain ⟨l, R, hl, hR, hs⟩ := h
  exact ⟨l, R, hl, hR, fun V hV => by rw [hs V hV, w962835, w962835, e V hV]⟩

theorem P.add {D D' : v445937 K} (h : P L Ω F D) (h' : P L Ω F D') : P L Ω F (D + D') := by
  obtain ⟨l, R, hl, hR, hs⟩ := h
  obtain ⟨l', R', hl', hR', hs'⟩ := h'
  refine ⟨l ++ l', R * R', fun u hu => ?_, hR.mul hR', fun V hV => ?_⟩
  · rcases List.mem_append.mp hu with hu | hu
    exacts [hl u hu, hl' u hu]
  · rw [w778945, w962835, hs V hV, hs' V hV, w962835, w962835, w962835, w962835,
      w633515 hR hR']
    exact mul_mul_mul_comm _ _ _ _

theorem P.w228978 {D : v445937 K} {S : Finset F} (hS : w534867 S) (h : P L Ω F (D + v510590 K S)) :
    P L Ω F D := by
  obtain ⟨l, R, hl, hR, hs⟩ := h
  refine ⟨l, S * R, hl, hS.mul hR, fun V hV => ?_⟩
  rw [hs V hV, w962835, w962835, w962835, w633515 hS hR, mul_assoc]

theorem P.v665726 : P L Ω F (0 : v445937 K) :=
  ⟨[], 1, fun u hu => by simp at hu, w605692, fun V _ => by
    rw [w536948, zero_add, w402296, w445680]⟩

theorem P.w236196 {u : F} (hu : w345138 Ω [u]) : P L Ω F (v510590 K {1, u}) :=
  ⟨[u], 1, hu, w605692, fun V _ => by
    rw [w504504, w536948, add_zero, w962835, w445680, mul_one]⟩

theorem P.v565515 {a : F} (ha : a ≠ 0) : P L Ω F (v510590 K {a}) :=
  ⟨[], {a⁻¹}, fun u hu => by simp at hu, ⟨a⁻¹, by simp, inv_ne_zero ha⟩, fun V _ => by
    rw [w536948, w402296, w962835, w451786 (S := {a}) ⟨a, by simp, ha⟩,
      w451786 (S := {a⁻¹}) ⟨a⁻¹, by simp, inv_ne_zero ha⟩]
    simp [map_inv₀, ha]⟩

theorem w079548 {S T : Finset F} (h : w534867 S) (h' : w534867 T) (V : ValuationSubring K) :
    v115716 (v510590 K (S ∪ T)) V = max (v115716 (v510590 K S) V) (v115716 (v510590 K T) V) := by
  rw [w451786 (w898385 h), w451786 h, w451786 h', Finset.sup_union]

theorem w979923 {a b : F} (ha : a ≠ 0) :
    w694117 L Ω (v510590 K {a, b}) (v510590 K {a} + v510590 K {1, b / a}) := fun V _ => by
  have w573381 : V.valuation (algebraMap F K a) ≠ 0 := by simp [ha]
  rw [w962835, w538253, w451786 (S := {a, b}) ⟨a, by simp, ha⟩, w451786 (S := {a}) ⟨a, by simp, ha⟩]
  simp only [Finset.sup_insert, Finset.sup_singleton, map_div₀]
  rw [mul_max, mul_one, mul_div_cancel₀ _ w573381]

theorem w874407 {A B C : Finset F} (hA : w534867 A) (hB : w534867 B) (hC : w534867 C) :
    w694117 L Ω (v510590 K (A ∪ B ∪ C) + v510590 K (A * B ∪ B * C ∪ C * A))
      (v510590 K (A ∪ B) + v510590 K (B ∪ C) + v510590 K (C ∪ A)) := fun V _ => by
  rw [w962835, w962835, w962835, w079548 (w898385 hA) hC, w079548 hA hB,
    w079548 (w898385 (hA.mul hB)) (hC.mul hA), w079548 (hA.mul hB) (hB.mul hC),
    w079548 hB hC, w079548 hC hA, w633515 hA hB, w633515 hB hC, w633515 hC hA]
  exact w881442 _ _ _

theorem Q : ∀ T : Finset F, 0 ∉ T → T.Nonempty →
    (∀ a ∈ T, ∀ b ∈ T, a ≠ b → P L Ω F (v510590 K {1, b / a})) → P L Ω F (v510590 K T) := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
  intro h0 w713276 H
  have sub : ∀ S ⊂ T, S.Nonempty → P L Ω F (v510590 K S) := fun S hS hSn =>
    ih S hS (fun h => h0 (hS.subset h)) hSn
      (fun a ha b hb hab => H a (hS.subset ha) b (hS.subset hb) hab)
  obtain ⟨a, ha⟩ := w713276
  have ha0 : a ≠ 0 := fun e => h0 (e ▸ ha)
  by_cases h1 : T.erase a = ∅
  · have hT : T = {a} := by
      ext z
      simp only [Finset.mem_singleton]
      constructor
      · intro hz
        by_contra hza
        have : z ∈ T.erase a := Finset.mem_erase.mpr ⟨hza, hz⟩
        rw [h1] at this
        simp at this
      · rintro rfl
        exact ha
    rw [hT]
    exact P.v565515 ha0
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr h1
  have hba : b ≠ a := Finset.ne_of_mem_erase hb
  have w108647 : b ∈ T := Finset.mem_of_mem_erase hb
  have w055743 : b ≠ 0 := fun e => h0 (e ▸ w108647)
  by_cases h2 : (T.erase a).erase b = ∅
  · have hT : T = {a, b} := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        by_contra hz'
        push Not at hz'
        have : z ∈ (T.erase a).erase b :=
          Finset.mem_erase.mpr ⟨hz'.2, Finset.mem_erase.mpr ⟨hz'.1, hz⟩⟩
        rw [h2] at this
        simp at this
      · rintro (rfl | rfl)
        exacts [ha, w108647]
    rw [hT]
    exact ((P.v565515 ha0).add (H a ha b w108647 hba.symm)).congr
      fun V hV => (w979923 ha0 V hV).symm
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr h2
  have hcb : c ≠ b := Finset.ne_of_mem_erase hc
  have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
  have w251034 : c ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
  set C := (T.erase a).erase b with hC
  have hsub : C ⊆ T := fun z hz => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
  have hT : T = {a} ∪ {b} ∪ C := by
    ext z
    simp only [Finset.mem_union, Finset.mem_singleton, hC, Finset.mem_erase]
    constructor
    · intro hz
      by_cases hza : z = a
      · exact Or.inl (Or.inl hza)
      by_cases hzb : z = b
      · exact Or.inl (Or.inr hzb)
      exact Or.inr ⟨hzb, hza, hz⟩
    · rintro ((rfl | rfl) | ⟨-, -, hz⟩)
      exacts [ha, w108647, hz]
  have n746359 : w534867 ({a} : Finset F) := ⟨a, by simp, ha0⟩
  have w523663 : w534867 ({b} : Finset F) := ⟨b, by simp, w055743⟩
  have w912468 : w534867 C := ⟨c, hc, fun e => h0 (e ▸ w251034)⟩
  have s1 : {a} ∪ {b} ⊂ T := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨c, w251034, ?_⟩
    · intro z hz
      simp only [Finset.mem_union, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [ha, w108647]
    · simp [hca, hcb]
  have s2 : {b} ∪ C ⊂ T := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨a, ha, ?_⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · rw [Finset.mem_singleton.mp hz]; exact w108647
      · exact hsub hz
    · simp [hC, hba.symm]
  have w624511 : C ∪ {a} ⊂ T := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨b, w108647, ?_⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · exact hsub hz
      · rw [Finset.mem_singleton.mp hz]; exact ha
    · simp [hC, hba]
  have w047994 := sub _ s1 ⟨a, by simp⟩
  have w260135 := sub _ s2 ⟨b, by simp⟩
  have w645496 := sub _ w624511 ⟨a, by simp⟩
  have e := w874407 (K := K) (L := L) (Ω := Ω) n746359 w523663 w912468
  rw [← hT] at e
  exact P.w228978 (w898385 (w898385 (n746359.mul w523663))) (((w047994.add w260135).add w645496).congr
    fun V hV => (e V hV).symm)

end Closed

section w569116

variable {y : F}

theorem w940078 (hy : w345138 Ω [y]) {α β : Ω} (hα : α ≠ 0) :
    algebraMap Ω F α * y + algebraMap Ω F β ≠ 0 := by
  intro h
  have hα' : algebraMap Ω F α ≠ 0 := (map_ne_zero _).mpr hα
  apply hy y (List.mem_singleton_self y) (-β / α)
  rw [map_div₀, map_neg, eq_div_iff hα']
  linear_combination h

theorem w091073 (hy : w345138 Ω [y]) {α β γ δ : Ω} (hα : α ≠ 0) (hd : α * δ - β * γ ≠ 0) :
    w345138 Ω [(algebraMap Ω F γ * y + algebraMap Ω F δ) /
      (algebraMap Ω F α * y + algebraMap Ω F β)] := by
  intro w hw c hc
  rw [List.mem_singleton.mp hw, div_eq_iff (w940078 hy hα)] at hc
  by_cases h : γ - c * α = 0
  · have hγ : algebraMap Ω F γ - algebraMap Ω F c * algebraMap Ω F α = 0 := by
      rw [← map_mul, ← map_sub, h, map_zero]
    have h2 : algebraMap Ω F (δ - c * β) = 0 := by
      rw [map_sub, map_mul]
      linear_combination hc - y * hγ
    have h3 : δ - c * β = 0 := (map_eq_zero_iff _ (algebraMap Ω F).injective).mp h2
    exact hd (by linear_combination α * h3 - β * h)
  · have w713276 : algebraMap Ω F γ - algebraMap Ω F c * algebraMap Ω F α ≠ 0 := by
      rw [← map_mul, ← map_sub]; exact (map_ne_zero _).mpr h
    apply hy y (List.mem_singleton_self y) ((c * β - δ) / (γ - c * α))
    rw [map_div₀, map_sub, map_sub, map_mul, map_mul, eq_div_iff w713276]
    linear_combination hc

def S (c : Ω) : Finset (Ω × Ω) := {(1, 0), (1, -1), (c, -(2 * c)), (c, -(3 * c))}

def r (y : F) (p : Ω × Ω) : F := algebraMap Ω F p.1 * y + algebraMap Ω F p.2

theorem w447360 {c : Ω} (hc : c ≠ 0) : ∀ p ∈ S c, p.1 ≠ 0 := by
  intro p hp
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp [hc]

theorem w864105 [CharZero Ω] {c : Ω} (hc : c ≠ 0) :
    ∀ p ∈ S c, ∀ q ∈ S c, p ≠ q → p.1 * q.2 - p.2 * q.1 ≠ 0 := by
  intro p hp q hq hpq
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hpq | (intro h; ring_nf at h; simp_all)

theorem w468405 {c : Ω} {a : F}
    (ha : a ∈ ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F)) :
    ∃ p ∈ S c, a = r y p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨(1, 0), by simp [S], by simp [r]⟩
  · exact ⟨(1, -1), by simp [S], by simp [r, sub_eq_add_neg]⟩
  · exact ⟨(c, -(2 * c)), by simp [S], by
    simp only [r, map_mul, map_neg, map_ofNat]; ring⟩
  · exact ⟨(c, -(3 * c)), by simp [S], by
    simp only [r, map_mul, map_neg, map_ofNat]; ring⟩

variable [IsAlgClosed K]

theorem w801699 {c : Ω}
    (hN : w534867 ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F)) :
    w694117 L Ω (v510590 K ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F))
      (v510590 K {1, algebraMap Ω F c} + v510590 K {1, y}) := fun V _ => by
  rw [w962835, w538253, w538253, w451786 hN]
  simp only [Finset.sup_insert, Finset.sup_singleton, map_mul, map_sub, map_one, map_ofNat]
  set X := algebraMap F K y
  have hB : max (V.valuation (X - 2)) (V.valuation (X - 3)) = max 1 (V.valuation X) := by
    rw [w304660 V (X - 2) (X - 3) (by ring), w255530 V (X - 1) (X - 2) (by ring),
      w255530 V X (X - 1) rfl]
  rw [← max_assoc, w304660 V X (X - 1) rfl, ← mul_max, hB, max_mul, one_mul]

theorem w270708 [CharZero Ω] (hy : w345138 Ω [y]) (u : F) : P L Ω F (v510590 K {1, u}) := by
  by_cases hu : w345138 Ω [u]
  · exact P.w236196 hu
  obtain ⟨c, rfl⟩ : ∃ c : Ω, u = algebraMap Ω F c := by
    by_contra hc
    push Not at hc
    exact hu fun w hw c => by rw [List.mem_singleton.mp hw]; exact hc c
  by_cases hc : c = 0
  · subst hc
    refine P.v665726.congr fun V _ => ?_
    rw [w402296, w538253]
    simp
  have h0 : (0 : F) ∉
      ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F) :=
    fun h => by
      obtain ⟨p, hp, e⟩ := w468405 h
      exact w940078 hy (w447360 hc p hp) e.symm
  have hN : w534867 ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F) :=
    ⟨y, by simp, fun e => h0 (by rw [← e]; simp)⟩
  have hQ := Q (L := L) (K := K) _ h0 ⟨y, by simp⟩ fun a ha b hb hab => by
    obtain ⟨p, hp, rfl⟩ := w468405 ha
    obtain ⟨q, hq, rfl⟩ := w468405 hb
    have hpq : p ≠ q := fun e => hab (e ▸ rfl)
    exact P.w236196 (w091073 hy (w447360 hc p hp) (w864105 hc p hp q hq hpq))
  exact P.w228978 (w556082 y) (hQ.congr (w801699 hN))

theorem v722780 {T : Finset F} (hT : w534867 T) : w694117 L Ω (v510590 K (T.erase 0)) (v510590 K T) :=
  fun V _ => by
  obtain ⟨s, hs, h0⟩ := hT
  rw [w451786 (S := T.erase 0) ⟨s, Finset.mem_erase.mpr ⟨h0, hs⟩, h0⟩, w451786 (S := T) ⟨s, hs, h0⟩]
  apply le_antisymm (Finset.sup_mono (Finset.erase_subset _ _))
  refine Finset.sup_le fun z hz => ?_
  by_cases w333658 : z = 0
  · simp [w333658]
  · exact Finset.le_sup (f := fun s => V.valuation (algebraMap F K s))
      (Finset.mem_erase.mpr ⟨w333658, hz⟩)

end w569116

end w332113

theorem w332113 : w045025 := by
  unfold w045025 w353862 w429653
  intro L Ω K _ _ _ _ _ t x hL hx F _ _ _ _ y hy T hT
  have := hx.closed
  have : CharZero L := hL.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have hm : w345138 Ω [y] := w581554 hx hy
  have w713276 : (T.erase 0).Nonempty :=
    let ⟨s, hs, h0⟩ := hT
    ⟨s, Finset.mem_erase.mpr ⟨h0, hs⟩⟩
  have hQ := w332113.Q (L := L) (Ω := Ω) (K := K) (T.erase 0) (by simp) w713276
    fun a _ b _ _ => w332113.w270708 hm (b / a)
  obtain ⟨l, R, hl, hR, hs⟩ := hQ.congr (w332113.v722780 hT)
  exact ⟨l, R, hl, hR, hs⟩

end w439130.w893729.w657597
