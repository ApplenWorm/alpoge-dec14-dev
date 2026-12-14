module
public import P.M36468

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.v509967

namespace w830890
variable {𝓛 : w412838} {w435135 w253276 : Type}

abbrev w231743 (𝓛 : w412838) := v188849 𝓛.T × (𝓛.w376745 ⊕ Fin 𝓛.w342685)
abbrev v010796 (𝓛 : w412838) := v188849 𝓛.T × Fin 𝓛.w816339

structure w671230 {w236689 w812906 I : Type} (tg : w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool)) (w197654 : I → Option w253276) : Prop where
  inj : ∀ i i' t, w197654 i = some t → w197654 i' = some t → i = i'
  used : ∀ t, (∃ i, w197654 i = some t) ↔ ∃ j s, tg j s = some (.inr (t, true))

variable (ν : w435135 ≃ w231743 𝓛) (w197654 : v010796 𝓛 → Option w253276)
def v672741 (n : 𝓛.w536022) : Option (w435135 ⊕ w253276 × Bool) :=
  n.2.elim (fun q => some (.inl (ν.symm (n.1, .inl q)))) (Sum.elim
    (fun r => (w197654 (n.1, r.1)).map fun t => .inr (t, r.2)) fun a => some (.inl (ν.symm (n.1, .inr a))))
def w585325 (z : w435135 ⊕ w253276 × Bool) : Option 𝓛.w536022 :=
  if h : ∃ n, v672741 ν w197654 n = some z then some h.choose else none
def w838232 (w222901 : 𝓛.w236689 → 𝓛.w046264 → F) (tg : 𝓛.w236689 → 𝓛.w812906 → Option (w435135 ⊕ w253276 × Bool)) : w308973 𝓛 :=
  ⟨w222901, fun j s => (tg j s).bind (w585325 ν w197654)⟩
def w219813 (o : Option w435135) : F := v777704 (∃ w : v188849 𝓛.T × 𝓛.w376745, o = some (ν.symm (w.1, .inl w.2)))
def w252960 (o : w231743 𝓛) : 𝓛.w536022 := (o.1, o.2.map id .inr)

lemma w048166 (o : w435135) : v672741 ν w197654 (w252960 (ν o)) = some (.inl o) := by
  rcases hx : ν o with ⟨g, q | a⟩ <;> simp [v672741, w252960, ← hx]
lemma w641510 : (w252960 (𝓛 := 𝓛)).Injective := by
  rintro ⟨g, q | a⟩ ⟨g', q' | a'⟩ h <;> simp_all [w252960]

variable {ν w197654} {w222901 : 𝓛.w236689 → 𝓛.w046264 → F} {tg : 𝓛.w236689 → 𝓛.w812906 → Option (w435135 ⊕ w253276 × Bool)} (ho : w671230 tg w197654)
include ho

lemma w442622 {n n' z} (h : v672741 ν w197654 n = some z) (h' : v672741 ν w197654 n' = some z) : n = n' := by
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> obtain ⟨g', q' | ⟨r', b'⟩ | a'⟩ := n' <;> rcases z with o | ⟨t, c⟩ <;>
    simp [v672741] at h h' <;> first | (have := ho.inj _ _ _ h.1 h'.1; simp_all) | (subst h; simp_all)

lemma w813299 {z n} : w585325 ν w197654 z = some n ↔ v672741 ν w197654 n = some z := by
  unfold w585325
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun hn => congrArg some (w442622 ho h.choose_spec hn)⟩
  · exact ⟨fun e => absurd e (by simp), fun hn => absurd ⟨n, hn⟩ h⟩

lemma w545433 {j s n} : (w838232 ν w197654 w222901 tg).src j s = some n ↔ ∃ z, tg j s = some z ∧ v672741 ν w197654 n = some z := by
  simp only [w838232, Option.bind_eq_some_iff, w813299 ho]

lemma w795874 (o : w435135) : w585325 ν w197654 (.inl o) = some (w252960 (ν o)) := by
  exact (w813299 ho).2 (w048166 ν w197654 o)
lemma w872363 {i t} (h : w197654 i = some t) (b) :
    w585325 ν w197654 (.inr (t, b)) = some (i.1, .inr (.inl (i.2, b))) := by
  exact (w813299 ho).2 (by simp [v672741, h])

variable [Fintype w253276] {E : (𝓛.w102026 → F) → w654877} {v : (w435135 → w689164 (𝓛.l + 1)) → w654877} (hw : w305226 E w222901 tg v)
include hw

omit ho in
lemma w005459 {j s j' s' z} (h : tg j s = some z) (h' : tg j' s' = some z) : j = j' ∧ s = s' := by
  have key : ((j, s) : 𝓛.w236689 × 𝓛.w812906) = (j', s') := by
    rcases z with o | ⟨t, b⟩
    · exact (hw.1 o).unique h h'
    · exact (((hw.2.1 t).resolve_right fun hn => hn b j s h) b).unique h h'
  simpa using key

lemma w174958 (t b) : (∃ i, w197654 i = some t) ↔ ∃ j s, tg j s = some (.inr (t, b)) := by
  rw [ho.used t]
  rcases hw.2.1 t with h | h
  · exact ⟨fun _ => (h b).exists.elim fun _ hs => ⟨_, _, hs⟩, fun _ => (h true).exists.elim fun _ hs => ⟨_, _, hs⟩⟩
  · exact ⟨fun ⟨j, s, hs⟩ => (h true j s hs).elim, fun ⟨j, s, hs⟩ => (h b j s hs).elim⟩

lemma w090811 {n z} (h : v672741 ν w197654 n = some z) : ∃ j s, tg j s = some z := by
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> simp [v672741] at h
  · subst h; exact (hw.1 _).exists.elim fun _ hs => ⟨_, _, hs⟩
  · obtain ⟨t, ht, rfl⟩ := h; exact (w174958 ho hw t b).1 ⟨_, ht⟩
  · subst h; exact (hw.1 _).exists.elim fun _ hs => ⟨_, _, hs⟩

private lemma w440126 {j s j' s' n} (h : (w838232 ν w197654 w222901 tg).src j s = some n)
    (h' : (w838232 ν w197654 w222901 tg).src j' s' = some n) : j = j' ∧ s = s' := by
  obtain ⟨z, hz, hn⟩ := (w545433 ho).1 h
  obtain ⟨z', hz', hn'⟩ := (w545433 ho).1 h'
  obtain rfl : z = z' := Option.some.inj (hn.symm.trans hn')
  exact w005459 hw hz hz'

lemma w480376 {j s n} (h : (w838232 ν w197654 w222901 tg).src j s = some n) :
    (w838232 ν w197654 w222901 tg).w049990 n = some j.2.1 := by
  have he : ∃ s : 𝓛.w236689 × 𝓛.w812906, (w838232 ν w197654 w222901 tg).src s.1 s.2 = some n := ⟨(j, s), h⟩
  rw [w308973.w049990, dite_eq_left he, (w440126 ho hw he.choose_spec h).1]

lemma w005341 {n} : (w838232 ν w197654 w222901 tg).w049990 n = none ↔ v672741 ν w197654 n = none := by
  refine ⟨fun h => by_contra fun hn => ?_, fun h => dite_eq_right fun ⟨⟨j, s⟩, hs⟩ => ?_⟩
  · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hn
    obtain ⟨j, s, hs⟩ := w090811 ho hw hz
    simp [w480376 ho hw ((w545433 ho).2 ⟨z, hs, hz⟩)] at h
  · obtain ⟨z, -, hz⟩ := (w545433 ho).1 hs
    simp [h] at hz

lemma w176612 {n c} (h : (w838232 ν w197654 w222901 tg).w049990 n = some c) :
    ∃ j s, j.2.1 = c ∧ tg j s = v672741 ν w197654 n := by
  have w713276 : v672741 ν w197654 n ≠ none := fun hn => by simp [(w005341 ho hw).2 hn] at h
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 w713276
  obtain ⟨j, s, hs⟩ := w090811 ho hw hz
  refine ⟨j, s, ?_, hs.trans hz.symm⟩
  rw [w480376 ho hw ((w545433 ho).2 ⟨z, hs, hz⟩)] at h
  exact Option.some.inj h

omit ho in
lemma w030053 : ∑ p, wt (fun s => w219813 ν ((tg p s).bind Sum.getLeft?)) ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by
  have hsum : ∑ p, wt (fun s => w219813 ν ((tg p s).bind Sum.getLeft?)) =
      #{x : 𝓛.w236689 × 𝓛.w812906 | w219813 ν ((tg x.1 x.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum]
  calc _ ≤ #((univ : Finset (v188849 𝓛.T × 𝓛.w376745)).image
        fun w => (some (.inl (ν.symm (w.1, .inl w.2))) : Option (w435135 ⊕ w253276 × Bool))) := by
        refine card_le_card_of_injOn (fun x => tg x.1 x.2) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        · simp only [mem_coe, mem_filter, mem_univ, true_and, w219813, w831236, Option.bind_eq_some_iff,
            Sum.getLeft?_eq_some_iff] at hx
          obtain ⟨w, z, hz, rfl⟩ := hx
          simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range]
          exact ⟨w, hz.symm⟩
        · simp only [mem_coe, mem_filter, mem_univ, true_and, w219813, w831236, Option.bind_eq_some_iff] at hx
          obtain ⟨w, z, hz, -⟩ := hx
          obtain ⟨h1, h2⟩ := w005459 hw hz (by rw [← show tg x.1 x.2 = tg y.1 y.2 from hxy]; exact hz)
          exact Prod.ext h1 h2
    _ ≤ #(univ : Finset (v188849 𝓛.T × 𝓛.w376745)) := card_image_le
    _ = 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by simp

lemma w985636 (c) : #{o : v188849 𝓛.T × 𝓛.w376745 | (w838232 ν w197654 w222901 tg).w049990 (o.1, .inl o.2) = some c} ≤
    ∑ a : v188849 𝓛.T × 𝓛.w464435, wt fun s => w219813 ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?) := by
  have hsum : ∑ a : v188849 𝓛.T × 𝓛.w464435, wt (fun s => w219813 ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) =
      #{x : (v188849 𝓛.T × 𝓛.w464435) × 𝓛.w812906 | w219813 ν ((tg (x.1.1, c, x.1.2) x.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum]
  calc _ ≤ #(((univ : Finset ((v188849 𝓛.T × 𝓛.w464435) × 𝓛.w812906)).filter
        fun x => w219813 ν ((tg (x.1.1, c, x.1.2) x.2).bind Sum.getLeft?) = 1).image
        fun x => tg (x.1.1, c, x.1.2) x.2) := by
        refine card_le_card_of_injOn (fun o => (some (.inl (ν.symm (o.1, .inl o.2))) : Option (w435135 ⊕ w253276 × Bool)))
          (fun o ho' => ?_) (fun o _ o' _ h => ?_)
        · simp only [mem_coe, mem_filter, mem_univ, true_and] at ho'
          obtain ⟨j, s, rfl, hs⟩ := w176612 ho hw ho'
          simp only [coe_image, coe_filter, mem_univ, true_and, Set.mem_image]
          refine ⟨((j.1, j.2.2), s), ?_, hs.trans (by simp [v672741])⟩
          simp only [w219813, w831236]
          exact ⟨o, by simp [hs, v672741]⟩
        · simpa [Prod.ext_iff] using h
    _ ≤ _ := card_image_le

lemma w435554 (h4 : card 𝓛.w812906 ≤ 2 ^ 𝓛.T) (hb : ∀ c, (𝓛.H + 1) *
      ∑ a : v188849 𝓛.T × 𝓛.w464435, wt (fun s => w219813 ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => w219813 ν ((tg p s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.w812906) :
    (w838232 ν w197654 w222901 tg).v364617 := by
  refine ⟨fun n j s j' s' h h' => w440126 ho hw h h', fun g q => ?_, fun g a => ?_, fun g r => ?_, fun c => ?_⟩
  · simp [w005341 ho hw, v672741]
  · simp [w005341 ho hw, v672741]
  · simp [w005341 ho hw, v672741]
  · refine (w985636 ho hw c).trans (Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos 𝓛.H))
    calc _ ≤ _ := hb c
      _ ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) + (𝓛.H + 1) * 2 ^ 𝓛.T :=
        Nat.add_le_add (w030053 hw) (Nat.mul_le_mul_left _ h4)
      _ = (𝓛.H + 1) * ((𝓛.π + 1) * 2 ^ 𝓛.T) := by ring

lemma w679380 (w : w231743 𝓛 → w689164 (𝓛.l + 1)) : (w838232 ν w197654 w222901 tg).val E w = v fun o => w (ν o) := by
  have w337813 : ∀ i, (w838232 ν w197654 w222901 tg).w049990 (i.1, .inr (.inl (i.2, false))) = none ↔ w197654 i = none :=
    fun i => by rw [w005341 ho hw]; simp [v672741]
  have w568858 : ∀ (y : w253276 → w689164 (𝓛.l + 1)) j s, ((w838232 ν w197654 w222901 tg).src j s).elim 0
      (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => (w197654 (n.1, r.1)).elim 0 y) fun a => w (n.1, .inr a))) =
      (tg j s).elim 0 (Sum.elim (fun o => w (ν o)) fun t => y t.1) := by
    intro y j s
    rcases hz : tg j s with _ | o | ⟨t, b⟩
    · simp [w838232, hz]
    · rw [show (w838232 ν w197654 w222901 tg).src j s = some (w252960 (ν o)) by simp [w838232, hz, w795874 ho]]
      rcases hx : ν o with ⟨g, q | a⟩ <;> simp [w252960, hx]
    · obtain ⟨i, hi⟩ := (w174958 ho hw t b).2 ⟨j, s, hz⟩
      rw [show (w838232 ν w197654 w222901 tg).src j s = some (i.1, .inr (.inl (i.2, b))) by simp [w838232, hz, w872363 ho hi]]
      simp [hi]
  rw [hw.2.2, w308973.val]
  symm
  refine w354934 (fun y i => (w197654 i).elim 0 y) (fun y _ => ⟨fun i hi => ?_, ?_⟩) (fun a b ha hb hab => ?_)
    (fun y' hy' => ?_)
  · simp [(w337813 i).1 hi]
  · refine Finset.prod_congr rfl fun j _ => congrArg E (funext fun p => ?_)
    rcases p with _ | ⟨s, k⟩
    · rfl
    · exact congrFun (w568858 y j s) k
  · funext t
    by_cases ht : ∃ i, w197654 i = some t
    · obtain ⟨i, hi⟩ := ht
      simpa [hi] using congrFun hab i
    · have hn : ∀ b' j s, tg j s ≠ some (.inr (t, b')) := fun b' j s h => ht ((w174958 ho hw t b').2 ⟨j, s, h⟩)
      rw [ha t hn, hb t hn]
  · refine ⟨fun t => if h : ∃ i, w197654 i = some t then y' h.choose else 0, fun t ht => ?_, funext fun i => ?_⟩
    · dsimp only
      rw [dite_eq_right]
      rintro ⟨i, hi⟩
      obtain ⟨j, s, h⟩ := (w174958 ho hw t true).1 ⟨i, hi⟩
      exact ht true j s h
    · rcases hi : w197654 i with _ | t
      · exact (hy' i ((w337813 i).2 hi)).symm
      · have h : ∃ i, w197654 i = some t := ⟨i, hi⟩
        simp only [Option.elim, dite_eq_left h]
        rw [ho.inj _ _ t h.choose_spec hi]

end w830890
end
end w357961.v810778
