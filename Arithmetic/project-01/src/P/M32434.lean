import P.M21129
import P.M35196
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped ContDiff Classical
open w341306 w341306.w776185
namespace w675311.w776185.w928675
variable {n N d k : ℕ} {J : Type}
section
variable {Z : w990568 n} {G ξ : J → w704041 N} {ε : Z.M → w427199 N} {κ : Z.M → ℝ → w427199 N} {c c' : w289150 n Z.M} {W W' : E n → E n} {p Y p' Y' : E n → E N} {x : Z.M}

def w063846 (G ξ : J → w704041 N) (ε : Z.M → w427199 N) (κ : Z.M → ℝ → w427199 N) (c : w289150 n Z.M) (W : E n → E n) (p Y : E n → E N) (x : Z.M) : Prop := Loc G ξ ε c p Y x ∧
  ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ W y ∧ ∃ γ : ℝ → E N, γ 0 = p y ∧ HasDerivAt γ (Y y + fderiv ℂ p y (W y)) 0 ∧ ∀ᶠ τ in 𝓝 (0 : ℝ), w314679 (γ τ) = κ (c.symm y) τ

theorem w955998 (pt : w736837) (h : w063846 G ξ ε κ c W p Y x) : ∀ᶠ y in 𝓝 (c x), w063846 G ξ ε κ c W p Y (c.symm y) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  filter_upwards [((pt n N 0 J Z.M G ε c c p p x).1 h2).2, h3.eventually_analyticAt, h4.eventually_nhds, h5.eventually_nhds, c.eventually_right_inverse' h2.1] with y a1 a2 a3 w560602 e
  refine ⟨⟨h1, a1, ?_, ?_⟩, ?_⟩ <;> rw [e]
  exacts [a2, a3, w560602]

theorem w999922 (pt : w736837) (h : w063846 G ξ ε κ c W p Y x) : ∀ᶠ x' in 𝓝 x, w063846 G ξ ε κ c W p Y x' := by
  filter_upwards [(c.continuousAt h.1.2.1.1).eventually (w955998 pt h), c.eventually_left_inverse h.1.2.1.1] with z a e
  rwa [e] at a

theorem w942729 (fl : w313805) (h : w063846 G ξ ε κ c W p Y x) : ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ (w142141 p Y) y := by
  filter_upwards [h.1.2.1.2, h.1.2.2.1.eventually_analyticAt] with y a b
  exact (fl n N p Y y a.1).2.2.2.2.2.1 (b.contDiffAt.restrict_scalars ℝ)

theorem w514042 (fl : w313805) {y : E n} (i : w566318 p y) (w : E n) : w142141 p (fun _ => Y y + fderiv ℂ p y w) y = w + w142141 p Y y := by
  refine ((fl n N p _ y i).2.2.2.2.1 _).2 fun u => ?_
  have e : Y y + fderiv ℂ p y w - fderiv ℂ p y (w + w142141 p Y y) = Y y - fderiv ℂ p y (w142141 p Y y) := by
    rw [map_add]
    abel
  exact (congrArg (w815918 (p y) · (fderiv ℂ p y u)) e).trans (((fl n N p Y y i).2.2.2.2.1 _).1 rfl u)

theorem w288154 (fl : w313805) (pt : w736837) (h : w063846 G ξ ε κ c W p Y x) (h' : w063846 G ξ ε κ c' W' p' Y' x) :
    (W' + w142141 p' Y') (c' x) = v159054 c c' (c x) ((W + w142141 p Y) (c x)) := by
  obtain ⟨-, a, s, w537118, hs⟩ := (pt n N 0 J Z.M G ε c c' p p' x).2 ((pt n N 0 J Z.M G ε c c p p x).1 h.1.2.1).1 ((pt n N 0 J Z.M G ε c' c' p' p' x).1 h'.1.2.1).1
  have l := c.left_inv h.1.2.1.1
  have l' := c'.left_inv h'.1.2.1.1
  have i := h.1.2.1.2.self_of_nhds
  have i' := h'.1.2.1.2.self_of_nhds
  obtain ⟨-, γ, w586492, g1, g2⟩ := h.2.self_of_nhds
  obtain ⟨-, γ', w606692, w457809, w972280⟩ := h'.2.self_of_nhds
  rw [l] at g2
  rw [l'] at w972280
  have z := hs.self_of_nhds.2
  rw [l] at z
  obtain ⟨b, hb⟩ := v870094 (s := s (c x)) g1 w457809 (w606692.trans_ne i'.2.1.1) (by rw [w586492, w606692, z])
    ((g2.and w972280).mono fun τ u i j => congrFun (congrFun (u.1.trans u.2.symm) i) j)
  have e : (c' ∘ c.symm) (c x) = c' x := congrArg c' l
  have := ((fl n N p (fun _ => Y (c x) + fderiv ℂ p (c x) (W (c x))) (c x) i.1).2.2.2.2.2.2.2 p' (fun _ => Y' (c' x) + fderiv ℂ p' (c' x) (W' (c' x))) (c' ∘ c.symm) s b
    (by rw [e]; exact i'.1) a w537118 (hs.mono fun _ u => u.2)).2 (hb.trans (by rw [w586492]))
  rw [e, w514042 fl i.1, w514042 fl i'.1] at this
  exact this

theorem w869040 {μ ν : Z.M → E n →L[ℝ] E n} (h : v113175 μ c W x) (h' : v113175 ν c W' x) : v113175 (μ + ν) c (W + W') x := by
  refine ⟨h.1, h.2.1, (h.2.2.and h'.2.2).mono fun y ⟨a, b⟩ => ⟨a.1.add b.1, ?_⟩⟩
  have e : w225892 (μ + ν) c y = w225892 μ c y + w225892 ν c y := by
    simp only [w225892, Pi.add_apply, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  have u : ∀ X Y : E n →L[ℝ] E n, v034485 (X + Y) = v034485 X + v034485 Y := fun X Y => w507944 _ X Y
  rw [e, fderiv_add (a.1.differentiableAt (by simp)) (b.1.differentiableAt (by simp)), u, u, a.2, b.2]

theorem v569708 (fl : w313805) (pt : w736837) (co : v947285) (κ : Z.M → ℝ → w427199 N) {μ₀ : Z.M → E n →L[ℝ] E n} (h₀ : w473805 (n := n) d G ξ ε μ₀) :
    ∃ μ' : Z.M → E n →L[ℝ] E n, (∀ c W p Y x, w063846 G ξ ε κ c W p Y x → v113175 μ' c W x) ∧
      ((∀ x, ∃ c W p Y, w063846 G ξ ε κ c W p Y x) → ∀ μ, w473805 (n := n) d G ξ ε μ → w148085 (μ' - μ)) := by
  obtain ⟨c1, c2⟩ := co n Z (fun c U x => ∃ W p Y, w063846 G ξ ε κ c W p Y x ∧ U = W + w142141 p Y) (by
    rintro c _ x ⟨W, p, Y, h, rfl⟩
    refine ⟨h.1.1, h.1.2.1.1, ?_⟩
    filter_upwards [h.2, w942729 fl h, w955998 pt h] with y a b e
    exact ⟨a.1.add b, W, p, Y, e, rfl⟩)
  obtain ⟨ν, hν⟩ := c1 (by
    rintro c _ c' _ x ⟨W, p, Y, h, rfl⟩ ⟨W', p', Y', h', rfl⟩
    have z : ∀ᶠ y in 𝓝 (c x), (W' + w142141 p' Y') (c' (c.symm y)) - v159054 c c' y ((W + w142141 p Y) y) = 0 := by
      filter_upwards [w955998 pt h, (c.tendsto_symm h.1.2.1.1).eventually (w999922 pt h'), c.eventually_right_inverse' h.1.2.1.1] with y a b e
      have := w288154 fl pt a b
      rw [e] at this
      exact sub_eq_zero.2 this
    exact z.eventually_nhds.mono fun y a => (differentiableAt_const (0 : E n)).congr_of_eventuallyEq a)
  have l : ∀ c W p Y x, w063846 G ξ ε κ c W p Y x → v113175 (μ₀ + ν) c W x := fun c W p Y x h => by
    have := w869040 (h₀.2.2 c p Y x h.1) (hν c _ x ⟨W, p, Y, h, rfl⟩)
    rwa [show -w142141 p Y + (W + w142141 p Y) = W by abel] at this
  refine ⟨μ₀ + ν, l, fun a μ h => c2 ?_ _ _ fun x => ?_⟩
  · rintro c _ c' _ x ⟨W, p, Y, h, rfl⟩ ⟨W', p', Y', h', rfl⟩
    exact w288154 fl pt h h'
  · obtain ⟨c, W, p, Y, b⟩ := a x
    exact ⟨c, W, _, l c W p Y x b, h.2.2 c p Y x b.1, W, p, Y, b, sub_neg_eq_add _ _⟩
end

variable {G : E k → J → w704041 N} {O : Set (E k)} {Z : E k → w990568 n} {ε : ∀ t, (Z t).M → w427199 N} {s : E k} {Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M} {D : Set (E n × E k)}
  {c₀ : w289150 n (Z s).M} {c : ∀ t : O, w289150 n (Z t).M} {φ : E n × E k → E n} {P : E n × E k → E N}

def w321856 (ε : ∀ t, (Z t).M → w427199 N) (Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M) (t : O) (v : E k) (x : (Z t).M) (τ : ℝ) : w427199 N :=
  if h : t.1 + τ • v ∈ O then ε (t.1 + τ • v) (Φ ⟨_, h⟩ ((Φ t).symm x)) else 0

theorem w996675 (m : w678736 G O Z ε s Φ D c₀ c φ P) (t : O) (v : E k) {ξ : J → w704041 N} {y : E n} (hy : (y, t.1) ∈ D)
    (l : Loc (G t) ξ (ε t) (c t) (fun y => P (y, t)) (fun y => fderiv ℂ P (y, t) (0, v)) (Φ t (c₀.symm y))) : ∃ W,
      w063846 (G t) ξ (ε t) (w321856 ε Φ t v) (c t) W (fun y => P (y, t)) (fun y => fderiv ℂ P (y, t) (0, v)) (Φ t (c₀.symm y)) ∧
        fderiv ℝ W (φ (y, t)) ∘L fderiv ℝ (fun y' => φ (y', t)) y = fderiv ℝ (fun y' => fderiv ℝ φ (y', t) (0, v)) y := by
  obtain ⟨e, he⟩ : ∃ e : OpenPartialHomeomorph (E n) (E n), ∀ y, (y, t.1) ∈ D → y ∈ e.source ∧ e y = φ (y, t) ∧ 0 < (fderiv ℝ (fun y => φ (y, t)) y).det :=
    ⟨c₀.symm.trans ((Φ t).toOpenPartialHomeomorph.trans (c t)), fun y a => ⟨⟨(m.sub a).1, trivial, (m.eq t y a).2.1.1⟩, (m.eq t y a).1, m.det _ a⟩⟩
  obtain ⟨w674330, w399631⟩ := v308409 m.isOpen m.smooth hy e he v
  refine ⟨_, ⟨l, ?_⟩, w399631⟩
  rw [(m.eq t y hy).1]
  refine w674330.mono ?_
  rintro _ ⟨z, a, rfl⟩
  have u : e.symm (φ (z, t)) = z := by rw [← (he z a).2.1, e.left_inv (he z a).1]
  refine ⟨w926364 m.isOpen m.smooth a e he v, fun τ => P (φ (z, t.1 + τ • v), t.1 + τ • v), by simp, ?_, (w300128 m.isOpen a v).mono fun τ b => ?_⟩
  · simp only [u]
    exact w727134 m.isOpen m.smooth a (m.eq t z a).2.2.2.1 v
  · have o : t.1 + τ • v ∈ O := (m.sub b).2
    have q := m.eq ⟨_, o⟩ z b
    have r := q.2.1.2.self_of_nhds.2.2.1
    rw [(c ⟨_, o⟩).left_inv q.2.1.1, q.1] at r
    rw [w321856, dif_pos o, ← (m.eq t z a).1, (c t).left_inv (m.eq t z a).2.1.1, Homeomorph.symm_apply_apply]
    exact r
end w928675

open w928675 in
theorem w796545 : w313805 → w736837 → v947285 → w605949 → w255824 → w709329 → w821432 := by
  intro fl pt co w161593 w470490 cl n N k d a b J _ U G Z ε w002935 pj s hs
  obtain ⟨O, w968591, w232236, w182991, Φ, mv⟩ := w470490 n N k d a b J U G Z ε w002935 pj s hs
  have vr := w161593.2 n N k d a b J U G Z ε w002935 pj
  have w015032 := fun D c₀ c φ P (m : w678736 G O Z ε s Φ D c₀ c φ P) (t : O) v y (hy : (y, t.1) ∈ D) => w996675 m t v hy ((vr t (w182991 t.2) v).2 (c t) P _ (m.w499379 t) (m.eq t y hy).2.1
    (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.1) (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.2.1))
  have ex : ∀ t v, ∃ μ' : (Z t).M → E n →L[ℝ] E n, ∀ h : t ∈ O, (∀ c W p Y x, w063846 (G t) (w219778 d G t v) (ε t) (w321856 ε Φ ⟨t, h⟩ v) c W p Y x → v113175 μ' c W x) ∧
      ∀ μ, w473805 (n := n) d (G t) (w219778 d G t v) (ε t) μ → w148085 (μ' - μ) := fun t v => by
    by_cases h : t ∈ O
    · obtain ⟨μ₀, h₀⟩ := (vr t (w182991 h) v).1
      obtain ⟨μ', u, w⟩ := v569708 fl pt co (w321856 ε Φ ⟨t, h⟩ v) h₀
      refine ⟨μ', fun _ => ⟨u, w fun x => ?_⟩⟩
      obtain ⟨x, rfl⟩ := (Φ ⟨t, h⟩).surjective x
      obtain ⟨D, c₀, c, φ, P, m, x0, w600782⟩ := mv x t h
      obtain ⟨W, e, -⟩ := w015032 D c₀ c φ P m ⟨t, h⟩ v _ w600782
      rw [c₀.left_inv x0] at e
      exact ⟨_, W, _, _, e⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose μ' hμ using ex
  refine ⟨O, w232236, w182991, Φ, μ', ⟨w968591, fun x t h => ?_, fun t => cl n N d J _ _ _ _ _ _ _ 1 (pj s hs) (pj t (w182991 t.2)) fun x => ?_, fun _ h => h.elim⟩, fun t h v => (hμ t v h).2⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, w600782⟩ := mv x t h
    refine ⟨D, c₀, c, φ, ⟨m.isOpen, m.sub, m.w069869, m.w499379, m.smooth, m.holo, m.det, fun t y a => ⟨(m.eq t y a).2.1.1, (m.eq t y a).1⟩,
      ⟨fun q => Matrix.of fun j l => w815918 (P (φ q, q.2)) (fderiv ℂ P (φ q, q.2) (Pi.single j 1, 0)) (fderiv ℂ P (φ q, q.2) (Pi.single l 1, 0)), ?_, fun t y a => ?_⟩,
      fun t y v a => ?_, fun _ h => h.elim⟩, x0, w600782⟩
    · exact continuousOn_pi.2 fun j => continuousOn_pi.2 fun l => w138151 m.smooth (fun q a => ⟨(m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.1,
        (m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.2.1.self_of_nhds.1⟩) w815918 (fun _ _ _ => rfl) _ _
    · have := ((pj t (w182991 t.2)).metric _ _ _ (m.w499379 t) (m.eq t y a).2.1).eq_of_nhds
      rw [(m.eq t y a).1] at this
      rw [this]
      simp only [v208596, v078156, v477196 (m.eq t y a).2.2.2.1]
    · obtain ⟨W, e, f⟩ := w015032 D c₀ c φ P m t v y a
      have := ((hμ t v t.2).1 _ _ _ _ _ e).2.2.self_of_nhds.2
      rw [(m.eq t y a).1] at this
      exact ⟨_, this.symm, f⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, w600782⟩ := mv x t t.2
    have q := m.eq t _ w600782
    rw [c₀.left_inv x0] at q
    refine ⟨c₀, c t, _, _, m.w069869, m.w499379 t, q.2.2.1, q.2.1, ?_, (w130823 m.isOpen w600782).mono fun y a => w347583 m.isOpen m.smooth a fun y a => (m.eq t y a).1⟩
    rw [Matrix.one_mulVec, q.1]
    exact q.2.2.2.2.2
end w675311.w776185
