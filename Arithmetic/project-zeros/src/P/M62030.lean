module
public import P.M44948
public import P.M21443
public import P.M22305
public import P.M19709
public import P.M92575
public import P.M39982
public import P.M30984
public import P.M61821

@[expose] public section

open Filter
noncomputable section
namespace w920300.w296662
open w357961 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444)
namespace w464698
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem w788684 {N : ℕ} {x : ZMod (p ^ (m + 1))} (h : (N : ZMod (p ^ (m + 1))) = x) :
    (p : v608917 p) ^ (m + 1) ∣ (x.val : v608917 p) - N := by
  have e : x.val ≡ N [MOD p ^ (m + 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, h]
  have d := map_dvd (Int.castRingHom (v608917 p)) e.symm.dvd
  simpa using d

theorem w640085 (z : v608917 p) (h : z.coeff 0 = 0) : (p : v608917 p) ∣ z := by
  by_cases hz : z = 0
  · exact hz ▸ dvd_zero _
  obtain ⟨n, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
  cases n with
  | zero => exact absurd (by simpa using h) hb
  | succ n => exact ⟨(p : v608917 p) ^ n * b, by ring⟩

theorem w480219 (x : v608917 p) (n : ℕ) : ∃ L : List (ℕ × w702044 p),
    (p : v608917 p) ^ n ∣ x - (L.map fun d => (p : v608917 p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨L, z, hz⟩ := ih
    obtain ⟨y, hy⟩ := w640085 (z - WittVector.teichmuller p (z.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    refine ⟨L ++ [(n, z.coeff 0)], y, ?_⟩
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    linear_combination hz + (p : v608917 p) ^ n * hy

theorem w916974 (v : w844553 p) : v.v341837 (m + 1) v := fun l => by simp

theorem v660856 {v v' : w844553 p} (h : v.v341837 (m + 1) v') : v'.v341837 (m + 1) v := fun l => by
  rw [← neg_sub]
  exact dvd_neg.2 (h l)

theorem w021584 {v v' v'' : w844553 p} (h : v.v341837 (m + 1) v') (h' : v'.v341837 (m + 1) v'') :
    v.v341837 (m + 1) v'' := fun l => by
  rw [← sub_add_sub_cancel _ (v' l)]
  exact dvd_add (h l) (h' l)

theorem w066613 {v v' w w' : w844553 p} (h : v.v341837 (m + 1) v') (h' : w.v341837 (m + 1) w') :
    (v + w).v341837 (m + 1) (v' + w') := fun l => by
  rw [Finsupp.add_apply, Finsupp.add_apply, add_sub_add_comm]
  exact dvd_add (h l) (h' l)

theorem w287567 (c : v608917 p) {v v' : w844553 p} (h : v.v341837 (m + 1) v') : (c • v).v341837 (m + 1) (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (h l) c

theorem w911845 (a : w617383 p m) (l : ℕ) : w018176 a l = ((a l).val : v608917 p) := rfl

theorem w717981 : w658767 ([] : List (w617383 p m × w702044 p)) = 0 := rfl

theorem w980208 (x : w617383 p m × w702044 p) (u : List (w617383 p m × w702044 p)) :
    w658767 (x :: u) = WittVector.teichmuller p x.2 • w018176 x.1 + w658767 u := by
  simp [w658767]

theorem w924933 (u u' : List (w617383 p m × w702044 p)) : w658767 (u ++ u') = w658767 u + w658767 u' := by
  simp [w658767]


def w282259 (l : ℕ) (L : List (ℕ × w702044 p)) : List (w617383 p m × w702044 p) :=
  L.map fun d => ((p : ZMod (p ^ (m + 1))) ^ d.1 • v663444 l, d.2)

theorem w721719 (l : ℕ) (L : List (ℕ × w702044 p)) : w658767 (w282259 (m := m) l L) =
    Finsupp.single l (L.map fun d =>
      WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : v608917 p)).sum := by
  induction L with
  | nil => simp [w282259, w717981]
  | cons d L ih =>
    rw [w282259, List.map_cons, w980208, ← w282259, ih, List.map_cons, List.sum_cons, Finsupp.single_add]
    congr 1
    simp only [w018176, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem w851351 {l : ℕ} (hl : l ≠ 0) (L : List (ℕ × w702044 p)) : ∀ y ∈ w282259 (m := m) l L, y.1 0 = 0 := by
  intro y hy
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
  simp [hl]

theorem w445459 (L : List (ℕ × w702044 p)) : (p : v608917 p) ^ (m + 1) ∣
    (L.map fun d => WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : v608917 p)).sum -
      (L.map fun d => (p : v608917 p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := w788684 (m := m) (N := p ^ d.1) (x := (p : ZMod (p ^ (m + 1))) ^ d.1) (by push_cast; rfl)
    push_cast at h
    have e : ∀ a b c e : v608917 p, a + b - (c + e) = (a - c) + (b - e) := fun _ _ _ _ => by ring
    rw [e]
    refine dvd_add ?_ ih
    have e' : WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : v608917 p) -
        (p : v608917 p) ^ d.1 * WittVector.teichmuller p d.2 =
        WittVector.teichmuller p d.2 * ((((p : ZMod (p ^ (m + 1))) ^ d.1).val : v608917 p) - (p : v608917 p) ^ d.1) := by
      ring
    rw [e']
    exact dvd_mul_of_dvd_right h _

theorem w811685 (l : ℕ) (x : v608917 p) : ∃ L : List (ℕ × w702044 p),
    (w658767 (w282259 (m := m) l L)).v341837 (m + 1) (Finsupp.single l x) := by
  obtain ⟨L, hL⟩ := w480219 x (m + 1)
  refine ⟨L, fun l' => ?_⟩
  rw [w721719]
  by_cases e : l' = l
  · subst e
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    have h := dvd_sub (w445459 (m := m) L) hL
    rwa [sub_sub_sub_cancel_right] at h
  · simp [Ne.symm e]

theorem w146985 (w : w844553 p) (hw : w 0 = 0) : ∃ u : List (w617383 p m × w702044 p), (∀ y ∈ u, y.1 0 = 0) ∧
    (w658767 u).v341837 (m + 1) w := by
  revert hw
  refine Finsupp.induction w (fun _ => ⟨[], by simp, by rw [w717981]; exact w916974 _⟩) ?_
  intro l x f hl hx ih hw
  have w029106 : f 0 = 0 ∨ l = 0 := by
    by_cases h : l = 0
    · exact .inr h
    · left
      simpa [Finsupp.single_apply, Ne.symm h] using hw
  have w308160 : l ≠ 0 := by
    rintro rfl
    apply hx
    simpa [Finsupp.notMem_support_iff.1 hl] using hw
  obtain ⟨u, hu, hc⟩ := ih (w029106.resolve_right w308160)
  obtain ⟨L, hL⟩ := w811685 (m := m) l x
  refine ⟨w282259 l L ++ u, fun y hy => ?_, ?_⟩
  · rcases List.mem_append.1 hy with h | h
    · exact w851351 w308160 L y h
    · exact hu y h
  · rw [w924933]
    exact w066613 hL hc

theorem w458541 (g : w234091 p m) (v v' : w844553 p) : w988010 g (v + v') = w988010 g v + w988010 g v' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem w930126 (g : w234091 p m) (c : v608917 p) (v : w844553 p) : w988010 g (c • v) = c • w988010 g v := by
  rw [w988010, Finsupp.sum_smul_index' fun k => zero_smul (v608917 p) (w018176 (g.1 (v663444 k))), w988010, Finsupp.smul_sum]
  simp only [smul_eq_mul, mul_smul]

theorem w993563 (g : w234091 p m) (v v' : w844553 p) : w988010 g (v - v') = w988010 g v - w988010 g v' :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _

theorem w578627 (g : w234091 p m) (v : w844553 p) (l : ℕ) :
    w988010 g v l = v.sum fun k x => x * w018176 (g.1 (v663444 k)) l := by
  rw [w988010, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]

theorem w571439 (g : w234091 p m) {v v' : w844553 p} (h : v.v341837 (m + 1) v') :
    (w988010 g v).v341837 (m + 1) (w988010 g v') := fun l => by
  rw [← Finsupp.sub_apply, ← w993563, w578627, Finsupp.sum]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (by rw [Finsupp.sub_apply]; exact h k) _

theorem w964989 (g : w234091 p m) (a : w617383 p m) : (w988010 g (w018176 a)).v341837 (m + 1) (w018176 (g.1 a)) :=
  fun l => by
    have hs : (w018176 a).support ⊆ a.support := Finsupp.support_mapRange
    rw [w578627, Finsupp.sum_of_support_subset _ hs _ fun k _ => zero_mul (w018176 (g.1 (v663444 k)) l), w911845]
    simp only [w911845]
    have key : ((∑ k ∈ a.support, (a k).val * (g.1 (v663444 k) l).val : ℕ) : ZMod (p ^ (m + 1))) = g.1 a l := by
      conv_rhs => rw [← Finsupp.sum_single a]
      rw [map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
      push_cast [ZMod.natCast_zmod_val]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have h := w788684 key
    push_cast at h
    rw [← dvd_neg, neg_sub]
    exact h

theorem w112142 (g : w234091 p m) (u : List (w617383 p m × w702044 p)) :
    (w988010 g (w658767 u)).v341837 (m + 1) (w658767 (u.map fun x => (g.1 x.1, x.2))) := by
  induction u with
  | nil =>
    rw [w717981, List.map_nil, w717981, w988010, Finsupp.sum_zero_index]
    exact w916974 _
  | cons x u ih =>
    rw [w980208, w458541, w930126, List.map_cons, w980208]
    exact w066613 (w287567 _ (w964989 g x.1)) ih

end w464698
end w920300.w296662
