import P.M21129
import P.M96607
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology
open scoped ContDiff
open w341306 w341306.w776185
namespace w675311.w776185
namespace w308390
variable {n N d : ℕ} {J : Type} {G ξ : J → w704041 N}
theorem v164908 {p : E n → E N} {y : E n} (h : w566318 p y) : p y ≠ 0 := fun z => one_ne_zero (h.2 1 0 (by rw [z, smul_zero, map_zero, add_zero])).1
theorem v075571 (fl : w313805) {p : E n → E N} {y : E n} (h : w566318 p y) (Y Y' : E n → E N) (a b : ℂ) (u : E n) (e : Y' y = b • Y y + a • p y + fderiv ℂ p y u) :
    w142141 p Y' y = b • w142141 p Y y + u := by
  refine ((fl n N p Y' y h).2.2.2.2.1 _).2 fun v => ?_
  have k : Y' y - fderiv ℂ p y (b • w142141 p Y y + u) = b • (Y y - fderiv ℂ p y (w142141 p Y y)) + a • p y := by
    rw [e, map_add, map_smul, smul_sub]
    abel
  rw [k]
  exact (v224196 (v164908 h) _ _ a b).trans (mul_eq_zero_of_right _ (((fl n N p Y y h).2.2.2.2.1 _).1 rfl v))
theorem w295565 (x u v : E N) (j : J) : w327731 G x (u - v) j = w327731 G x u j - w327731 G x v j := by
  simp only [w327731, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
variable {Z : w990568 n} {ε : Z.M → w427199 N} {w : Z.M → E n} {f : Z.M → ℂ} {c c' : w289150 n Z.M} {p p' : E n → E N} {m : Z.M} {v v' : E N}
variable (G ξ w f c p) in
def T (y : E n) (v : E N) : Prop := (∀ j, w327731 G (p y) v j = eval (p y) (ξ j)) ∧ w530770 (p y) v = f (c.symm y) * w530770 (p y) (p y) ∧ w142141 p (fun _ => v) y = w996800 w c y
theorem w145165 (fl : w313805) (h : w478944 G ε c p m) (t : T G ξ w f c p (c m) v) (t' : T G ξ w f c p (c m) v') : v = v' := by
  obtain ⟨i, -, -, k⟩ := h.2.self_of_nhds
  obtain ⟨a, u, e⟩ := (k (v - v')).1 (_root_.funext fun j => (w295565 _ _ _ j).trans (sub_eq_zero.2 ((t.1 j).trans (t'.1 j).symm)))
  have s := v075571 fl i (fun _ => v') (fun _ => v) a 1 u (by rw [one_smul, add_assoc, ← e, add_sub_cancel])
  rw [t.2.2, t'.2.2, one_smul, left_eq_add] at s
  rw [s, map_zero, add_zero] at e
  have q : a * w530770 (p (c m)) (p (c m)) = 0 := (dotProduct_smul a _ _).symm.trans ((congrArg (w530770 (p (c m))) e.symm).trans
    ((dotProduct_sub _ _ _).trans (sub_eq_zero.2 (t.2.1.trans t'.2.1.symm))))
  rwa [(mul_eq_zero.1 q).resolve_right (nz (v164908 i)), zero_smul, sub_eq_zero] at e
theorem v563462 (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d) {x : E N} (a : ℂ) (h : ∀ j, w327731 G x v j = eval x (ξ j)) (j : J) :
    w327731 G (a • x) (a • v) j = eval (a • x) (ξ j) := (w559493 (hG j) a x v).trans ((congrArg _ (h j)).trans (hom (hξ j) a x).symm)
theorem w632206 (fl : w313805) (pt : w736837) (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d) (hc : w660551 c) (h : w478944 G ε c p m) (h' : w478944 G ε c' p' m)
    (t : T G ξ w f c p (c m) v) : ∃ s : ℂ, p' (c' m) = s • p (c m) ∧ T G ξ w f c' p' (c' m) (s • v) := by
  obtain ⟨-, w698502, s, as, hs⟩ := (pt n N d J Z.M G ε c c' p p' m).2 ((pt n N d J Z.M G ε c c' p p' m).1 h).1 ((pt n N d J Z.M G ε c' c p' p m).1 h').1
  have e : (c' ∘ c.symm) (c m) = c' m := congrArg c' (c.left_inv h.1)
  have q : p' (c' m) = s (c m) • p (c m) := (congrArg p' e).symm.trans hs.self_of_nhds.2
  have k := ((fl n N p (fun _ => v) (c m) h.2.self_of_nhds.1).2.2.2.2.2.2.2 p' (fun _ => s (c m) • v) (c' ∘ c.symm) s 0
    ((congrArg (w566318 p') e).mpr h'.2.self_of_nhds.1) w698502 as (hs.mono fun _ k => k.2)).2 (by rw [zero_smul, add_zero])
  refine ⟨s (c m), q, ?_, ?_, ?_⟩
  · rw [q]
    exact v563462 hG hξ _ t.1
  · have := t.2.1
    rw [c.left_inv h.1] at this
    rw [q, c'.left_inv h'.1]
    exact (w479638 _ _ _).trans ((congrArg _ this).trans ((mul_left_comm _ _ _).trans (congrArg _ (w479638 _ _ _).symm)))
  · rw [e, t.2.2] at k
    rw [k]
    simp only [w996800, w255332, v159054, c.left_inv h.1, c'.left_inv h'.1]
    exact v113546 _ c c' (mem_chart_source _ m) h.1 (hc m m ⟨h.1, mem_chart_source _ m⟩).2 w698502.differentiableAt _
theorem v807956 (w464246 : v714409) (fl : w313805) {μ : Z.M → E n →L[ℝ] E n} (pr : v547096 d G Z ε) (w136914 : w473805 d G ξ ε μ) (hc : w660551 c) (h : w478944 G ε c p m)
    (hw : ∀ x ∈ c.source, v113175 μ c (w996800 w c) x ∧ ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ l, v024928 l (f ∘ c.symm) (c x) = ∑ j, w996800 w c (c x) j * w646849 Z.g c (c x) j l) :
    ∃ V, AnalyticAt ℂ V (c m) ∧ ∀ᶠ y in 𝓝 (c m), T G ξ w f c p y (V y) := by
  obtain ⟨Y, L⟩ := w136914.2.1 c p m hc h
  obtain ⟨H, hH⟩ : ∃ H, H = -w142141 p Y - w996800 w c := ⟨_, rfl⟩
  have aH : AnalyticAt ℂ H (c m) := w464246 n _ H _ (((w136914.2.2 c p Y m L).2.2.and (hw m h.1).1.2.2).mono fun y k => hH ▸
    w810144 (k.1.1.differentiableAt (by simp)) (k.2.1.differentiableAt (by simp)) fun u =>
      smul_right_injective (E n) (by norm_num : (1 / 2 : ℝ) ≠ 0) (DFunLike.congr_fun (k.1.2.symm.trans k.2.2) u))
  have ap := h.2.self_of_nhds.1.1
  obtain ⟨W, hW⟩ : ∃ W : E n → E N, W = Y + fun z => fderiv ℂ p z (H z) := ⟨_, rfl⟩
  have w841399 : AnalyticAt ℂ W (c m) := hW ▸ L.2.2.1.add (v987712 ap aH)
  have w638097 : ∀ y, W y = Y y + fderiv ℂ p y (H y) := congrFun hW
  have w239445 : ∀ y, H y = -w142141 p Y y - w996800 w c y := congrFun hH
  have w382730 : AnalyticAt ℂ ((fun z => w530770 (p z) (W z) / w530770 (p z) (p z)) + f ∘ c.symm) (c m) := w464246 n _ _ _ (by
    filter_upwards [h.2, w841399.eventually_analyticAt, c.open_target.mem_nhds (c.map_source h.1), pr.metric c p m hc h] with y i a o g
    obtain ⟨-, s, q⟩ := hw _ (c.map_target o)
    rw [c.right_inv o] at s q
    refine w959152 (w972899 i.1.1 a (v164908 i.1)) (s.differentiableAt (by simp)) fun l => (smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℂ) ≠ 0)).1 ((smul_add _ _ _).trans ?_)
    refine (congrArg₂ (· + ·) (((fl n N p W y i.1).2.2.2.2.2.2.1 a).1 l) (q l)).trans ?_
    rw [v075571 fl i.1 Y W 0 1 (H y) (by rw [w638097, one_smul, zero_smul, add_zero]), g, w239445, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [one_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring)
  refine ⟨_, (w382730.smul ap).sub w841399, ?_⟩
  filter_upwards [h.2, L.2.2.2] with y i k
  obtain ⟨a, ha⟩ : ∃ a, a = w530770 (p y) (W y) / w530770 (p y) (p y) + f (c.symm y) := ⟨_, rfl⟩
  refine (congrArg (fun a : ℂ => T G ξ w f c p y (a • p y - W y)) ha).mp ⟨fun j => ?_, ?_, ?_⟩
  · rw [show a • p y - W y = a • p y + fderiv ℂ p y (-H y) - Y y by rw [w638097, map_neg]; abel, w295565, (i.2.2.2 _).2 ⟨_, _, rfl⟩, Pi.zero_apply]
    linear_combination -k j
  · have z : w530770 (p y) (p y) ≠ 0 := nz (v164908 i.1)
    have : w530770 (p y) (a • p y - W y) = a * w530770 (p y) (p y) - w530770 (p y) (W y) := (dotProduct_sub _ _ _).trans (congrArg (· - _) (dotProduct_smul a _ _))
    rw [this, ha, add_mul, div_mul_cancel₀ _ z, add_sub_cancel_left]
  · rw [v075571 fl i.1 Y _ a (-1) (-H y) (show a • p y - W y = _ by rw [w638097, map_neg, neg_one_smul]; abel), w239445, neg_one_smul]
    abel
variable (G ξ ε w f) in
def S (x v : E N) : Prop := ∃ (c : w289150 n Z.M) (p : E n → E N) (m : Z.M) (a : ℂ) (u : E N), a ≠ 0 ∧ w660551 c ∧ w478944 G ε c p m ∧ x = a • p (c m) ∧ v = a • u ∧ T G ξ w f c p (c m) u
theorem S.w145165 (fl : w313805) (pt : w736837) (pr : v547096 d G Z ε) (hξ : ∀ j, (ξ j).IsHomogeneous d) {x : E N} (s : S G ξ ε w f x v) (s' : S G ξ ε w f x v') : v = v' := by
  obtain ⟨c, p, m, a, u, a0, hc, h, e, rfl, t⟩ := s
  obtain ⟨c', p', m', a', u', w308026, -, h', e', rfl, t'⟩ := s'
  have k : ∀ {c : w289150 n Z.M} {p m} {a : ℂ}, a ≠ 0 → w478944 G ε c p m → w314679 (a • p (c m)) = ε m := fun {c p m a} a0 h =>
    (Matrix.ext fun i j => w869194 _ a0 i j).trans (h.2.self_of_nhds.2.2.1.trans (congrArg ε (c.left_inv h.1)))
  obtain rfl : m = m' := pr.lines.1.injective ((k a0 h).symm.trans ((congrArg w314679 (e.symm.trans e')).trans (k w308026 h')))
  obtain ⟨s, q, r⟩ := w632206 fl pt pr.form hξ hc h h' t
  rw [q, smul_smul, e] at e'
  rw [← w308390.w145165 fl h' r t', smul_smul, smul_left_injective ℂ (v164908 h.2.self_of_nhds.1) e']
end w308390
open w308390 in
theorem w589140 : v714409 → w313805 → w736837 → w170231 → w960306 → w943419 := by
  intro w464246 fl pt ge gc n N k d a b J _ U G Z ε w002935 w314679 t ht ξ μ w f w136914 hw
  have pr := w314679 t ht
  have cs : ∀ x ∈ v439092 (G t), ∀ a : ℂ, a ≠ 0 → a • x ∈ v439092 (G t) := fun x h a n => ⟨smul_ne_zero n h.1, fun j => (hom (pr.form j) a x).trans (mul_eq_zero_of_right _ (h.2 j))⟩
  have key : ∀ x ∈ v439092 (G t), ∃ F : E N → E N, (∀ i, AnalyticAt ℂ (F · i) x) ∧ ∀ᶠ z in 𝓝 x, z ∈ v439092 (G t) → S (G t) ξ (ε t) w f z (F z) := fun x hx => by
    obtain ⟨Ω, D, O, l, L, P, g, w954912, w269608, -, lx⟩ := ge n N k d a b J U G w002935 t ht x hx
    have w600782 := (g.w069986 t w269608 x ⟨hx, w954912⟩ lx).1
    obtain ⟨A, -, φ, -, q⟩ := gc n N k d J G Ω D O l L P g ⟨_, w600782⟩
    obtain ⟨c, rfl, -, r⟩ := q t w269608 pr.form _ _ pr.lines
    have hc : w660551 c := (pr.w499379 c).2 fun m o => ⟨_, (r m o).2.2⟩
    obtain ⟨V, w828161, hV⟩ := v807956 w464246 fl pr w136914 hc (r _ (c.map_target w600782)).2.2 fun m o => hw c m hc o
    rw [c.right_inv w600782] at w828161 hV
    obtain ⟨e1, e2, w694113⟩ := w308390.ext l x L lx w828161
    refine ⟨_, e1, ?_⟩
    filter_upwards [w694113, e2.eventually (g.w187987.1.mem_nhds w954912), ((L.continuous.tendsto x).comp e2).eventually hV] with z z0 w934220 s hz
    obtain ⟨o, e⟩ := g.w069986 t w269608 _ ⟨cs z hz _ (inv_ne_zero z0), w934220⟩ ((dotProduct_smul _ _ _).trans (inv_mul_cancel₀ z0))
    refine ⟨c, _, _, _, _, z0, hc, (r _ (c.map_target o)).2.2, ?_, rfl, ?_⟩
    · rw [c.right_inv o, e, smul_inv_smul₀ z0]
    · rw [c.right_inv o]
      exact s
  choose! F w020604 hF using key
  have sF := fun x hx => (hF x hx).self_of_nhds hx
  refine ⟨fun i x => F x x i, fun i x hx => ⟨_, w020604 x hx i, ?_⟩, fun x hx => ⟨fun i s s0 => ?_, fun j => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin, (hF x hx).filter_mono nhdsWithin_le_nhds] with z hz s
    exact congrFun ((sF z hz).w145165 fl pt pr w136914.1 (s hz)) i
  · obtain ⟨c, p, m, a, u, a0, hc, h, e, e', r⟩ := sF x hx
    exact congrFun ((sF _ (cs x hx s s0)).w145165 fl pt pr w136914.1 (v' := s • F x x)
      ⟨c, p, m, s * a, u, mul_ne_zero s0 a0, hc, h, (congrArg _ e).trans (smul_smul _ _ _), (congrArg _ e').trans (smul_smul _ _ _), r⟩) i
  · obtain ⟨c, p, m, a, u, -, -, -, e, e', r⟩ := sF x hx
    have := v563462 pr.form w136914.1 a r.1 j
    rwa [← e, ← e'] at this
end w675311.w776185
