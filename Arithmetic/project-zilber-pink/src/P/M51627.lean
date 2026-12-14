import P.M19359
import P.M98250
import P.M91603

set_option autoImplicit false
noncomputable section
namespace w228282.v542856
open w810138 Matrix Complex MvPolynomial Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n M : ℕ}

theorem w753168 (l : w326116) (w747348 : w971503) {T : w300491 (g + (n + 1))} (hT : T ∈ w982834 g (n + 1)) (t : ℂ) (k : w247873 g (n + 1) M) :
    co M (T + v276023 g n t) k = ex ((v821038 k.1 0 : ℂ) * (t * v821038 k.1 0) / 2) * co M T k := by
  obtain ⟨c1, c2, w915672, w905775⟩ := w949853 l hT (w203570 (n := n) t)
  rw [v276023, (((w747348 g _).1 _ c1).2.2.2 M k).1, (((w747348 g _).1 _ hT).2.2.2 M k).1, c2, w915672, w905775, add_mulVec, dotProduct_add,
    add_div, w795808, ← mul_assoc, mul_comm]
  congr 3
  simp [smul_mulVec, single_mulVec, dotProduct, Function.update_apply]
theorem w229894 (l : w326116) {T T' : w300491 (g + (n + 1))} (hT : T ∈ w982834 g (n + 1)) :
    T' ∈ v460018 (v482476 g (w087680 n)) T ↔ ∃ t, T' = T + v276023 g n t := by
  rw [(((l.w556812 g _).2.2 T hT).2.2.2.2.2 _ w006807).2.2.2]
  exact ⟨fun ⟨S, a, b⟩ => let ⟨t, e⟩ := w707713.1 a; ⟨t, by rw [b, v276023, e]⟩, fun ⟨t, e⟩ => ⟨_, w707713.2 ⟨t, rfl⟩, e⟩⟩
theorem w270155 (l : w326116) (w747348 : w971503) {T : w300491 (g + (n + 1))} (hT : T ∈ w982834 g (n + 1)) {f : w300491 (g + (n + 1)) → ℂ}
    (hf : f ∈ F.w357546 (co M)) : AnalyticOnNhd ℂ (fun t => f (T + v276023 g n t)) Set.univ := by
  obtain ⟨k, P, -, -, rfl⟩ := hf
  refine fun t _ => w239122 (fun i => ?_) P
  simp only [w753168 l w747348 hT, ex]
  fun_prop
theorem w548406 : Module.finrank ℚ (w087680 n) = 1 := finrank_span_singleton fun e => by simpa using congrFun (congrFun e 0) 0

variable (G : w486896) (l : w326116) (k : w582045) (b : w920562) {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))} (hg : w767388 g M c 𝒯)
  {D : v974137 g (n + 1) M (w087680 n)} {D₀ : v974137 g (n + 1) M ⊥}
include b hg in
theorem w844588 {W : Set (w300491 (g + (n + 1)))} : F.v556251 (w982834 g (n + 1)) D.w357546 W ↔
    F.v556251 (w982834 g (n + 1)) (F.w357546 (co M)) W ∧ ∀ T ∈ W, v460018 (v482476 g (w087680 n)) T ⊆ W := by
  have := ((b.w946606 g _ M c 𝒯 hg _ D).2.1 ⊤).2.1 W
  rwa [Subfield.coe_top] at this
include G l k b hg in
theorem w109388 {W : Set (w300491 (g + (n + 1)))} (h : F.w989219 (w982834 g (n + 1)) D.w357546 W) :
    F.w989219 (w982834 g (n + 1)) (F.w357546 (co M)) W ∧
      F.dim (w982834 g (n + 1)) (F.w357546 (co M)) W = F.dim (w982834 g (n + 1)) D.w357546 W + 1 := by
  have H : v405338 := ⟨G.f.w586532, G.f.w524808, l.w057649, l.w051665, l.w176739, l.w751528⟩
  obtain ⟨c1, c2⟩ := (w844588 b hg).1 h.1
  have core : ∀ Y, F.v556251 (w982834 g (n + 1)) (F.w357546 (co M)) Y →
      F.v556251 (w982834 g (n + 1)) D.w357546 {T ∈ w982834 g (n + 1) | ∀ t, T + v276023 g n t ∈ Y} := fun Y w234395 =>
    (w844588 b hg).2 ⟨w185545 (fun _ h => h.1) fun T hT w905124 => by
      obtain ⟨t, ht⟩ := not_forall.1 fun h => w905124 ⟨hT, h⟩
      obtain ⟨f, x, y, z⟩ := w756166 (w749296 (a := fun T => T + v276023 g n t) (fun T h => w192593 H h t) _ id
        (fun T h => ⟨1, one_ne_zero, by rw [one_smul]; exact funext (w753168 l b.hB1 h t)⟩) w234395) hT fun h => ht h.2
      exact ⟨f, x, fun q hq => y q ⟨hq.1, hq.2 t⟩, z⟩, fun T hT T' h' => by
      obtain ⟨t, rfl⟩ := (w229894 l hT.1).1 h'
      exact ⟨h'.1, fun u => by rw [w435194 H hT.1]; exact hT.2 _⟩⟩
  have z0 : ∀ T : w300491 (g + (n + 1)), T + v276023 g n 0 = T := fun T => by
    rw [v276023, zero_smul, show v394629 g (0 : w300491 (n + 1)) = 0 from (w906326 g _).map_zero, add_zero]
  have w743629 : F.w989219 (w982834 g (n + 1)) (F.w357546 (co M)) W := ⟨c1, h.2.1, fun Y Z w234395 w519884 s => by
    refine (h.2.2 _ _ (core Y w234395) (core Z w519884) fun T hT => ?_).imp (fun x T hT => z0 T ▸ (x hT).2 0)
      fun x T hT => z0 T ▸ (x hT).2 0
    have m := w042137 c1 hT
    by_contra hn
    obtain ⟨t, ht⟩ := not_forall.1 fun h => hn (Or.inl ⟨m, h⟩)
    obtain ⟨u, hu⟩ := not_forall.1 fun h => hn (Or.inr ⟨m, h⟩)
    obtain ⟨f, x1, w838305, w862646⟩ := w756166 w234395 (w192593 H m t) ht
    obtain ⟨f', w223984, y2, w501625⟩ := w756166 w519884 (w192593 H m u) hu
    exact ((w270155 l b.hB1 m x1).eq_zero_or_eq_zero_of_mul_eq_zero (w270155 l b.hB1 m w223984) (fun w _ =>
      mul_eq_zero.2 ((s (c2 T hT ((w229894 l m).2 ⟨w, rfl⟩))).imp (w838305 _) (y2 _))) isPreconnected_univ).elim
      (fun e => w862646 (e t trivial)) fun e => w501625 (e u trivial)⟩
  refine ⟨w743629, ?_⟩
  obtain ⟨⟨w942810, w457948⟩, w309973⟩ := b.w409611 g (n + 1) M c 𝒯 hg
  obtain ⟨s, hs⟩ := ((G.f.w177008 _ _ _ D.θ).1 W h.1).1
  obtain ⟨_, _, K, -, w475049, w303567, -, -, w629055⟩ := w881357 s
  have w067778 : F.v556251 (w982834 g (n + 1)) (F.w704162 D.θ K) W := w467120 (Subfield.closure_le.2 w629055) hs
  obtain ⟨w087246, w105579, w358612⟩ := (b.w946606 g _ M c 𝒯 hg _ D).2.1 K
  obtain ⟨p, p1, p2⟩ := (G.f.w508321 _ _ _ _ _ w457948).1 W K w743629 (Set.countable_coe_iff.1 w303567)
  have m := w042137 c1 p1
  have e1 : F.v807956 (w982834 g (n + 1)) (co M) K p = W := (w540491 ((w105579 W).1 w067778).1 p1).antisymm p2
  have e2 : D.v807956 K p = W := (w540491 w067778 p1).antisymm fun T t => ⟨(p2 t).1, fun f hf => (p2 t).2 f (w087246 hf)⟩
  obtain ⟨c₀, h₀⟩ := Function.ne_iff.1 (w457948.ne p m)
  have w694113 := (((G.f.w508321 _ _ _ _ _ w457948).2 w309973 K w475049 p m).2 c₀ h₀).2
  have w033666 := (w358612 p m).2.2.1 w475049
  have w574061 := (w358612 p m).2.2.2 ((c2 p p1).trans p2)
  rw [e1] at w694113
  rw [e2] at w033666
  rw [w548406] at w574061
  rw [w033666, ← w574061]
  exact eq_of_forall_le_iff fun j => (w694113 j).trans ((k.hRK _ _ K _ _ (w457948.ne p m) (w457948.ne p m)).1 c₀ h₀ j).symm
include G l in
theorem w927567 {S : Set (w300491 (g + (n + 1)))} (h : D₀.w060384 S) {x : w300491 (g + (n + 1))} (hx : x ∈ w982834 g (n + 1))
    (s : v460018 (v482476 g (w087680 n)) x ⊆ S) : D.w060384 S := by
  obtain ⟨𝔥, T, a, -, rfl⟩ := h
  obtain ⟨-, nu, mu, -⟩ := ((l.w556812 g _).2.2 x hx).2.2.2.2.2 _ w006807
  obtain ⟨Dc, Φ, Ξ, ch⟩ := l.w447628 g _ _ x nu
  obtain ⟨w802905, w538570, w179563, -, w225275⟩ := ch.op
  obtain ⟨_, ⟨γ, hγ, rfl⟩, y⟩ := l.w966735 g _ _ Dc Φ ((fun γ : w467740 (g + (n + 1)) => v089970 γ.1 '' v460018 𝔥 T) '' (w457624 g (n + 1) M : Set _))
    w802905 (w538570.isConnected ⟨0, w179563⟩) ch.w464246 ((Set.to_countable _).image _) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨𝔩, cl⟩ := w648601 G γ 𝔥
      obtain ⟨w617143, -, w020316, -⟩ := (w120770 G l (w822929 l hγ) cl).2.2 _ a.1
      exact ⟨𝔩, _, w617143 (a.w831843 l), w020316⟩) (by rw [w225275]; exact fun _ h => h.1)
    ⟨0, w179563, Filter.mem_of_superset (w802905.mem_nhds w179563) fun w hw => by
      obtain ⟨γ, hγ, T', x1, w838305⟩ := s (w225275 ▸ Set.mem_image_of_mem Φ hw)
      exact ⟨_, ⟨γ, hγ, rfl⟩, T', x1, w838305.symm⟩⟩
  obtain ⟨𝔩, cl⟩ := w648601 G γ 𝔥
  obtain ⟨-, w617143, w020316, -⟩ := (w120770 G l (w822929 l hγ) cl).2.2 _ a.1
  simp only [w225275, w020316] at y
  have w273546 := (w617143 a).w784722.1 (y (w529582 _ hx))
  rw [← (w617143 a).w898133 w273546] at y
  refine ⟨𝔥, T, a, (w120770 G l (w208700 l (w822929 l hγ)) (w066414 γ cl)).2.1 _ fun A hA => ?_, rfl⟩
  obtain ⟨Y, hY, rfl⟩ := ((l.w057649 g _).2.2.1 _ A).1 hA
  have e1 := ((l.w077218 g _ _ x nu).2.2.2.1 𝔩 (w273546.w831843 l)).2.2.1
  have e2 : w481299 (v482476 g (w087680 n) ⊓ 𝔩) x = w481299 (v482476 g (w087680 n)) x :=
    Submodule.eq_of_le_of_finrank_le (e1.le.trans inf_le_left) (w875499 l nu (w273546.w831843 l) y)
  exact (l.w077218 g _ 𝔩 x (w273546.w831843 l)).2.2.2.2 Y ((e2.ge.trans e1.le) (w320647 hY x)).2
include G l k b hg in
theorem w636702 (sp : D.Spec) (w415444 : F.w755641 (w982834 g (n + 1)) (F.w357546 (co M)) D₀.w060384) {V W : Set (w300491 (g + (n + 1)))}
    (w246706 : F.v556251 (w982834 g (n + 1)) D.w357546 V) (o : F.w061664 (w982834 g (n + 1)) D.w357546 D.w060384 V W) :
    F.w061664 (w982834 g (n + 1)) (F.w357546 (co M)) D₀.w060384 V W ∧ {S | D₀.w060384 S ∧ W ⊆ S} = {S | D.w060384 S ∧ W ⊆ S} := by
  obtain ⟨x, hx⟩ := o.1.2.1
  have eq : ∀ W', W ⊆ W' → {S | D₀.w060384 S ∧ W' ⊆ S} = {S | D.w060384 S ∧ W' ⊆ S} := fun W' s => Set.ext fun S =>
    and_congr_left fun h => ⟨fun a => w927567 G l a (w042137 o.1.1 hx) ((((w844588 b hg).1 o.1.1).2 x hx).trans (s.trans h)),
      fun ⟨𝔥, T, a, u, e⟩ => ⟨𝔥, T, a, (w061898 bot_le).trans u, e⟩⟩
  obtain ⟨⟨w942810, w457948⟩, w309973⟩ := b.w409611 g (n + 1) M c 𝒯 hg
  have no := (G.f.w602140 _ _ _ _ _ w457948).1
  obtain ⟨s1, s2⟩ := w109388 G l k b hg o.1
  refine ⟨⟨s1, o.2.1, fun W' w247127 w187560 w850106 => ?_⟩, eq W subset_rfl⟩
  obtain ⟨s, hs⟩ := ((G.f.w177008 _ _ _ D.θ).1 V w246706).1
  obtain ⟨_, _, K, -, w475049, w303567, -, -, w629055⟩ := w881357 s
  obtain ⟨w087246, w105579, -⟩ := (b.w946606 g _ M c 𝒯 hg _ D).2.1 K
  obtain ⟨p, p1, p2⟩ := (G.f.w508321 _ _ _ _ _ w457948).1 W' K w247127 (Set.countable_coe_iff.1 w303567)
  have w223984 : W' ⊆ D.v807956 K p := fun T t => ⟨(p2 t).1, fun f hf => (p2 t).2 f (w087246 hf)⟩
  have y2 := ((G.f.w508321 _ _ _ D.θ D.𝒯 D.model).2 (b.w946606 g _ M c 𝒯 hg _ D).1 K w475049 p (w042137 w247127.1 p1)).1
  have w501625 := o.2.2 _ y2 (w187560.trans_subset w223984) (w540491 (w467120 (Subfield.closure_le.2 w629055) hs) (w850106 p1))
  obtain ⟨S, hS⟩ := w415444.2 W s1
  obtain ⟨S', hS'⟩ := w415444.2 W' w247127
  have a := hS
  have a' := hS'
  rw [eq W subset_rfl] at a
  rw [eq W' w187560.subset] at a'
  have a'' : IsLeast {S | D.w060384 S ∧ F.v807956 (w982834 g (n + 1)) D.θ K p ⊆ S} S' :=
    ⟨⟨a'.1.1, w540491 (w467120 (w374978 K) (v974137.w880715 G sp a'.1.1)) (a'.1.2 p1)⟩,
      fun _ h => a'.2 ⟨h.1, w223984.trans h.2⟩⟩
  have w743629 := fun S h => (sp.sub S h).1
  have d1 := (w109388 G l k b hg (w743629 S a.1.1)).2
  have d2 := (w109388 G l k b hg (w743629 S' a'.1.1)).2
  have d3 := (w109388 G l k b hg y2).2
  have w485701 := (G.f.w398042 _ _ _ no).2.2.2.1 W' (F.v807956 (w982834 g (n + 1)) D.θ K p) w223984
  unfold F.w316019 at w501625 ⊢
  rw [w228282.K.w745139.w776991 (D.w318652 G).bdd w743629 a, w228282.K.w745139.w776991 (D.w318652 G).bdd w743629 a''] at w501625
  rw [w228282.K.w745139.w776991 no.bdd w415444.1 hS, w228282.K.w745139.w776991 no.bdd w415444.1 hS']
  omega
end w228282.v542856
