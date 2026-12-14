import P.M60356

open Filter
noncomputable section
namespace w439130.w906888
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
    (p : v608917 p) ^ n ∣ x - (L.map fun d =>
        (p : v608917 p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨L, z, hz⟩ := ih
    obtain ⟨y, hy⟩ := w640085 (z - WittVector.teichmuller p (z.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
          WittVector.constantCoeff_apply,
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

theorem w287567 (c : v608917 p) {v v' : w844553 p} (h : v.v341837 (m + 1) v') :
    (c • v).v341837 (m + 1) (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (h l) c

theorem w911845 (a : w617383 p m) (l : ℕ) : w018176 a l = ((a l).val : v608917 p) := rfl

theorem w717981 : w658767 ([] : List (w617383 p m × w702044 p)) = 0 := rfl

theorem w980208 (x : w617383 p m × w702044 p) (u : List (w617383 p m × w702044 p)) :
    w658767 (x :: u) = WittVector.teichmuller p x.2 • w018176 x.1 + w658767 u := by
  simp [w658767]

theorem w924933 (u u' : List (w617383 p m × w702044 p)) : w658767 (u ++ u') =
    w658767 u + w658767 u' := by
  simp [w658767]

def w282259 (l : ℕ) (L : List (ℕ × w702044 p)) : List (w617383 p m × w702044 p) :=
  L.map fun d => ((p : ZMod (p ^ (m + 1))) ^ d.1 • v663444 l, d.2)

theorem w721719 (l : ℕ) (L : List (ℕ × w702044 p)) : w658767 (w282259 (m := m) l L) =
    Finsupp.single l (L.map fun d =>
      WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : v608917 p)).sum := by
  induction L with
  | nil => simp [w282259, w717981]
  | cons d L ih =>
    rw [w282259, List.map_cons, w980208, ← w282259, ih, List.map_cons, List.sum_cons,
        Finsupp.single_add]
    congr 1
    simp only [w018176, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem w851351 {l : ℕ} (hl : l ≠ 0) (L : List (ℕ × w702044 p)) : ∀ y ∈ w282259 (m := m) l L,
    y.1 0 = 0 := by
  intro y hy
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
  simp [hl]

theorem w445459 (L : List (ℕ × w702044 p)) : (p : v608917 p) ^ (m + 1) ∣
    (L.map fun d => WittVector.teichmuller p d.2 *
        (((p : ZMod (p ^ (m + 1))) ^ d.1).val : v608917 p)).sum -
      (L.map fun d => (p : v608917 p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := w788684 (m := m) (N := p ^ d.1) (x := (p : ZMod (p ^ (m + 1))) ^ d.1)
        (by push_cast; rfl)
    push_cast at h
    have e : ∀ a b c e : v608917 p, a + b - (c + e) = (a - c) + (b - e) := fun _ _ _ _ => by ring
    rw [e]
    refine dvd_add ?_ ih
    have e' : WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : v608917 p) -
        (p : v608917 p) ^ d.1 * WittVector.teichmuller p d.2 =
        WittVector.teichmuller p d.2 * ((((p : ZMod (p ^ (m + 1))) ^ d.1).val : v608917 p) - (p :
            v608917 p) ^ d.1) := by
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

theorem w146985 (w : w844553 p) (hw : w 0 = 0) : ∃ u : List (w617383 p m × w702044 p),
    (∀ y ∈ u, y.1 0 = 0) ∧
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

theorem w458541 (g : w234091 p m) (v v' : w844553 p) : w988010 g (v + v') =
    w988010 g v + w988010 g v' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem w930126 (g : w234091 p m) (c : v608917 p) (v : w844553 p) : w988010 g (c • v) =
    c • w988010 g v := by
  rw [w988010, Finsupp.sum_smul_index' fun k => zero_smul (v608917 p) (w018176 (g.1 (v663444 k))), w988010,
      Finsupp.smul_sum]
  simp only [smul_eq_mul, mul_smul]

theorem w993563 (g : w234091 p m) (v v' : w844553 p) : w988010 g (v - v') =
    w988010 g v - w988010 g v' :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _

theorem w578627 (g : w234091 p m) (v : w844553 p) (l : ℕ) :
    w988010 g v l = v.sum fun k x => x * w018176 (g.1 (v663444 k)) l := by
  rw [w988010, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]

theorem w571439 (g : w234091 p m) {v v' : w844553 p} (h : v.v341837 (m + 1) v') :
    (w988010 g v).v341837 (m + 1) (w988010 g v') := fun l => by
  rw [← Finsupp.sub_apply, ← w993563, w578627, Finsupp.sum]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (by rw [Finsupp.sub_apply]; exact h k) _

theorem w964989 (g : w234091 p m) (a : w617383 p m) :
    (w988010 g (w018176 a)).v341837 (m + 1) (w018176 (g.1 a)) :=
  fun l => by
    have hs : (w018176 a).support ⊆ a.support := Finsupp.support_mapRange
    rw [w578627, Finsupp.sum_of_support_subset _ hs _ fun k _ =>
        zero_mul (w018176 (g.1 (v663444 k)) l), w911845]
    simp only [w911845]
    have key : ((∑ k ∈ a.support, (a k).val * (g.1 (v663444 k) l).val : ℕ) : ZMod (p ^ (m + 1))) =
        g.1 a l := by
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

omit [Fact p.Prime] in
theorem w072332 {g : w234091 p m} (hH : v481252 g (hyp 1 0) = hyp 1 0) {v : w617383 p m}
    (w573381 : v 0 = 0) : g.1 v 0 = 0 :=
  w705900.1 (hH.le (Submodule.mem_map_of_mem (w705900.2 w573381)))

omit [Fact p.Prime] in
theorem v938846 {g : w234091 p m} (hg : g.1 (v663444 0) = v663444 0) (v : w617383 p m) : g.1 v =
    v 0 • v663444 0 + g.1 (v.erase 0) := by
  conv_lhs => rw [← Finsupp.single_add_erase 0 v]
  rw [map_add, ← Finsupp.smul_single_one, map_smul, hg]

omit [Fact p.Prime] in
theorem w742305 {g : w234091 p m} (hg : g.1 (v663444 0) = v663444 0) (hH : v481252 g (hyp 1 0) = hyp 1 0) (u : w617383 p m) :
    g * w519805 0 u = w519805 0 (g.1 u) * g := by
  have off : ∀ v : w617383 p m, g.1 (v.erase 0) 0 = 0 :=
      fun v => w072332 hH Finsupp.erase_same
  have zero : ∀ v : w617383 p m, g.1 v 0 = v 0 := fun v => by
    rw [v938846 hg v, Finsupp.add_apply, off, add_zero, Finsupp.smul_apply, smul_eq_mul]
    simp
  have erase : (g.1 u).erase 0 = g.1 (u.erase 0) := by
    rw [v938846 hg u, Finsupp.erase_add,
        Finsupp.erase_of_notMem_support (f := g.1 (u.erase 0)) (by simpa using off u)]
    simp
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change g.1 ((w519805 0 u).1 v) = (w519805 0 (g.1 u)).1 (g.1 v)
  rw [w892202, w892202, map_add, map_smul, zero, erase]

section Action
variable {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {g : w234091 p m}

theorem w269225 (hg : g.1 (v663444 0) = v663444 0) (hH : v481252 g (hyp 1 0) = hyp 1 0) (u : w617383 p m) (D : ℕ)
    (t : w702044 p) :
    X.a g * X.w868153 0 u D t = X.w868153 0 (g.1 u) D t * X.a g := by
  have fix : X.w677758 g (X.w110838 0) = X.w110838 0 := by
    rw [← X.w571133, X.w456032 hH (u := 0) (by simpa using hg) 0]
    simp
  have comm : ∀ s : (w702044 p)ˣ, X.a g * w287216 ((X.w110838 0).tor p D s) =
      w287216 ((X.w110838 0).tor p D s) * X.a g :=
    fun s => by rw [X.w434651, fix]
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨s, rfl⟩
  · rw [X.w951076, X.w951076, mul_one, one_mul]
  · simp only [w248723.w868153, s.ne_zero, dite_false, Units.mk0_val]
    rw [← map_inv]
    simp only [mul_assoc]
    rw [← mul_assoc (X.a g), comm, mul_assoc, ← mul_assoc (X.a g) (X.a (w519805 0 u)), ← map_mul,
        w742305 hg hH,
      map_mul, mul_assoc, comm]

theorem w034250 (hg : g.1 (v663444 0) = v663444 0) (hH : v481252 g (hyp 1 0) = hyp 1 0) (u : List (w617383 p m × w702044 p))
    (D : ℕ) :
    X.a g * X.w942977 D u = X.w942977 D (u.map fun x => (g.1 x.1, x.2)) * X.a g := by
  induction u with
  | nil => simp [w248723.w942977]
  | cons x u ih =>
    simp only [w248723.w942977, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, w269225 X hg hH, mul_assoc, ih, mul_assoc]

theorem w804047 (hg : g.1 (v663444 0) = v663444 0) (hH : v481252 g (hyp 1 0) = hyp 1 0) (u : List (w617383 p m × w702044 p))
    (D : ℕ) :
    X.a g • X.w857491 D u = X.w857491 D (u.map fun x => (g.1 x.1, x.2)) := by
  rw [w248723.w857491, w248723.w857491, ← mul_smul, w034250 X hg hH, mul_smul,
      X.w217645 g (.inl (Submodule.fg_span_singleton _))]
  congr 2
  rw [v481252, Submodule.map_span, Set.image_singleton]
  simp [hg]

end Action

def w754840 (a : ℕ) (t : w702044 p) (u : List (w617383 p m × w702044 p)) : List (w617383 p m × w702044 p) :=
  u.flatMap fun x => [(x.1 - x.1 a • v663444 a, x.2), (x.1 a • v663444 a, t * x.2)]

theorem w566824 {a : ℕ} (ha : a ≠ 0) (t : w702044 p) {u : List (w617383 p m × w702044 p)}
    (hu : ∀ x ∈ u, x.1 0 = 0) :
    ∀ x ∈ w754840 a t u, x.1 0 = 0 := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [hu y hy, Ne.symm ha]

theorem w378583 (a : ℕ) (t : w702044 p) (u : List (w617383 p m × w702044 p)) (l : ℕ) :
    w658767 (w754840 a t u) l = if l =
        a then WittVector.teichmuller p t * w658767 u l else w658767 u l := by
  induction u with
  | nil => simp [w754840, w717981]
  | cons x u ih =>
    rw [w754840, List.flatMap_cons, ← w754840, w924933, w980208, w980208,
        w717981,
      w980208]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, w911845, ih, map_mul,
        add_zero]
    by_cases e : l = a
    · subst e
      simp only [↓reduceIte, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      simp
      ring
    · simp [e]

theorem w061496 {a : ℕ} (t : w702044 p) {u : List (w617383 p m × w702044 p)} {w : w844553 p}
    (h : (w658767 u).v341837 (m + 1) w) :
    (w658767 (w754840 a t u)).v341837 (m + 1) (w.update a (WittVector.teichmuller p t * w a)) :=
        fun l => by
  rw [w378583, Finsupp.update_apply]
  split_ifs with e
  · subst e
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (h l) _
  · exact h l

def w209897 (u : List (w617383 p m × w702044 p)) : w351584 p m ℕ :=
  u.map fun x => (x.1, fun i => w945090 i x.2)

def w360341 (a : ℕ) (u : List (w617383 p m × w702044 p)) : w335606 (ℕ → w702044 p) :=
  (u.map fun x => ((x.1 a).val : ℤ) • w059037 fun i => w945090 i x.2).sum

def w333550 (a : ℕ) (u : List (w617383 p m × w702044 p)) : v141761 p m ℕ :=
  v208596 (u.map fun x => (x.1 - x.1 a • v663444 a, fun i => w945090 i x.2))

theorem w393278 (c : ZMod (p ^ (m + 1))) (v : w617383 p m) : ((c.val : ℤ)) • v = c • v := by
  rw [← Int.cast_smul_eq_zsmul (ZMod (p ^ (m + 1))), Int.cast_natCast, ZMod.natCast_zmod_val]

theorem w768938 (a : ℕ) (u : List (w617383 p m × w702044 p)) :
    v208596 (w209897 u) = w942729 (w360341 a u) (v663444 a) + w333550 a u := by
  induction u with
  | nil => simp [w209897, w360341, w333550, v208596, w552403]
  | cons x u ih =>
    simp only [w209897, w360341, w333550, List.map_cons, List.sum_cons, w510296] at ih ⊢
    rw [ih, w193066, w614168, w393278]
    have e : (Finsupp.single (fun i => w945090 i x.2) x.1 : v141761 p m ℕ) =
        Finsupp.single (fun i => w945090 i x.2) (x.1 a • v663444 a) +
          Finsupp.single (fun i => w945090 i x.2) (x.1 - x.1 a • v663444 a) := by
      rw [← Finsupp.single_add, add_sub_cancel]
    rw [e]
    abel

theorem w581290 (a : ℕ) (u : List (w617383 p m × w702044 p)) (s : ℕ → w702044 p) :
    w333550 a u s a = 0 := by
  classical
  induction u with
  | nil => simp [w333550, v208596]
  | cons x u ih =>
    simp only [w333550, List.map_cons, w510296] at ih ⊢
    rw [Finsupp.add_apply, Finsupp.add_apply, ih, Finsupp.single_apply]
    split_ifs <;> simp

theorem w443425 (D : ℕ) (t s : w702044 p) : w945090 D (t * s) =
    w945090 D t * w945090 D s :=
  map_mul _ t s

theorem w983465 (r s : ℕ → w702044 p) (z : ℤ) : w059037 r * (z • w059037 s) = z • w059037 (r * s) := by
  rw [mul_smul_comm, w059037, w059037, w059037, MonoidAlgebra.single_mul_single, one_mul]

theorem w262463 (a : ℕ) (t : (w702044 p)ˣ) (u : List (w617383 p m × w702044 p)) :
    v208596 (w209897 (w754840 a (t : w702044 p) u)) =
      w942729 ((w059037 fun i => ((w717125 i t : (w702044 p)ˣ) : w702044 p)) * w360341 a u)
               (v663444 a) + w333550 a u := by
  induction u with
  | nil => simp [w209897, w754840, w360341, w333550, v208596, w552403]
  | cons x u ih =>
    have e : (fun i => w945090 i ((t : w702044 p) * x.2)) =
        (fun i => ((w717125 i t : (w702044 p)ˣ) : w702044 p)) * fun i => w945090 i x.2 :=
      funext fun i => w443425 i _ _
    simp only [w209897, w754840, w360341, w333550, List.flatMap_cons, List.map_append,
        List.map_cons,
      List.map_nil, List.sum_cons, w472652, w510296] at ih ⊢
    rw [ih, mul_add, w193066, w983465, w614168, w393278, ← e, show v208596 ([] : w351584 p m ℕ) =
        0 from rfl]
    abel

section Points
variable {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ)

def w486140 (u : List (w617383 p m × w702044 p)) (D : ℕ) : Ω.F := X.w857491 D (w270168 D u)

def w004030 (w : w844553 p) (y : Ω.F) : Prop :=
  ∃ u : List (w617383 p m × w702044 p), (∀ x ∈ u, x.1 0 = 0) ∧
  (w658767 u).v341837 (m + 1) w ∧ w775657 p (w486140 X u) y

def w233729 (w : w844553 p) : Ω.F := @Classical.epsilon _ ⟨X.ζ ⊥⟩ (w004030 X w)

omit [Fact p.Prime] in
theorem w574898 {L : Type} [w694147 L] {x x' : ℕ → w560912 L} {y : w560912 L}
    (h : ∃ c : ℝ, ∀ᶠ D in atTop, w623087 (x D) (x' D) (c / (p : ℝ) ^ D)) (h' : w775657 p x' y) :
        w775657 p x y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD => add_div c c' ((p : ℝ) ^ D) ▸ hD.1.trans hD.2⟩

theorem w778246 (lim : w521680) (hcg : w560354 X) (hca : w909774 X)
    (u : List (w617383 p m × w702044 p)) (w : w844553 p) (hu : ∀ x ∈ u, x.1 0 = 0)
    (hw : (w658767 u).v341837 (m + 1) w) :
    w775657 p (w486140 X u) (w233729 X w) := by
  obtain ⟨y, hy⟩ := (lim p Ω (w486140 X u)).1 (hca u)
  obtain ⟨u', hu', hw', hl⟩ := Classical.epsilon_spec (p := w004030 X w) ⟨y, u, hu, hw, hy⟩
  exact w574898 (hcg u u' hu hu' (w021584 hw (v660856 hw'))) hl

theorem w936044 (lim : w521680) (hcg : w560354 X) (hca : w909774 X) (g : w234091 p m)
    (w : w844553 p)
    (hw : w 0 = 0) (hg : g.1 (v663444 0) = v663444 0) (hH : v481252 g (hyp 1 0) = hyp 1 0) :
    X.a g • w233729 X w = w233729 X (w988010 g w) := by
  obtain ⟨u, hu, hc⟩ := w146985 (m := m) w hw
  have hu' : ∀ x ∈ u.map (fun x => (g.1 x.1, x.2)), x.1 0 = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact w072332 hH (hu y hy)
  have w043798 : w775657 p (w486140 X (u.map fun x => (g.1 x.1, x.2)))
      (X.a g • w233729 X w) := by
    obtain ⟨c, hc'⟩ := w778246 X lim hcg hca u w hu hc
    refine ⟨c, hc'.mono fun D hD => ?_⟩
    have e : w486140 X (u.map fun x => (g.1 x.1, x.2)) D = X.a g • w486140 X u D := by
      rw [w486140, w486140, w804047 X hg hH]
      simp [w270168, List.map_map, Function.comp_def]
    rw [e]
    exact hD.smul _
  exact (lim p Ω _).2.1 _ _ w043798 (w778246 X lim hcg hca _ _ hu'
    (w021584 (v660856 (w112142 g u)) (w571439 g hc)))

theorem w724061 {a : ℕ} (ha : a ≠ 0) (t : (w702044 p)ˣ) (u : List (w617383 p m × w702044 p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, w623087 (w287216 ((X.w110838 a).tor p D (w717125 D t)) • w486140 X u D)
      (w486140 X (w754840 a (t : w702044 p) u) D) (c / (p : ℝ) ^ D) := by
  have s₁ := (X.w399605 (w209897 u)).smul fun D i => w287216 ((X.w110838 a).tor p D (w717125 i t))
  rw [w768938 a u] at s₁
  have s₂ := X.w686296 ha (w360341 a u) (w581290 a u) fun i => w717125 i t
  have s₃ := X.w399605 (w209897 (w754840 a (t : w702044 p) u))
  rw [w262463 a t u] at s₃
  obtain ⟨c, hc⟩ := s₁.trans (s₂.trans s₃.symm)
  have e : ∀ v : List (w617383 p m × w702044 p), ∀ D, X.v662648 (w209897 v) D D = w486140 X v D :=
      fun v D => by
    simp [w248723.v662648, w351584.at, w209897, w486140, w270168, List.map_map, Function.comp_def]
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have h := hD D
  simp only at h
  rwa [e, e] at h

theorem w882313 (lim : w521680) (hcg : w560354 X) (hca : w909774 X) {a : ℕ}
    (t : (w702044 p)ˣ)
    (w : w844553 p) (ha : a ≠ 0) (hw : w 0 = 0) :
    w775657 p (fun D => w287216 ((X.w110838 a).tor p D (w717125 D t)) • w233729 X w)
      (w233729 X (w.update a (WittVector.teichmuller p (t : w702044 p) * w a))) := by
  obtain ⟨u, hu, hc⟩ := w146985 (m := m) w hw
  obtain ⟨c₁, h₁⟩ := w778246 X lim hcg hca u w hu hc
  obtain ⟨c₂, h₂⟩ := w724061 X ha t u
  obtain ⟨c₃, h₃⟩ := w778246 X lim hcg hca _ _ (w566824 ha _ hu)
      (w061496 (t : w702044 p) hc)
  refine ⟨c₁ + c₂ + c₃, (h₁.and (h₂.and h₃)).mono fun D hD => ?_⟩
  have h := ((hD.1.smul (w287216 ((X.w110838 a).tor p D (w717125 D t)))).symm.trans hD.2.1).trans hD.2.2
  rwa [← add_div, ← add_div] at h

end Points

end w464698

open w464698 in
theorem w513083 : w464698 := by
  intro lim p _ m Ω κ X _ hcg hca
  exact ⟨{ pt := w233729 X
           word := fun u w hu hw => w778246 X lim hcg hca u w hu hw
           move := fun g w hw hg hH => w936044 X lim hcg hca g w hw hg hH
           w208618 := fun a t w ha hw => w882313 X lim hcg hca t w ha hw }⟩

end w439130.w906888
