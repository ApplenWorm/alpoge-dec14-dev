import P.M05445
import P.M91164

set_option autoImplicit false
noncomputable section
namespace w228282.v542856
open w810138 Matrix MvPolynomial w056784 w056784.v542856
open w228282.w018871 (w216983 w637745 w348806)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w531518 (G : w486896) (l : w326116) (k : w582045) (b : w920562) (w959335 : w588623) (go : w638137) (sp : w701412) (z : w216983) : w255455 := by
  intro g r M hM hd Γ h1 hN V w246706 δ 𝒢 w475049 w951878
  classical
  have H : v405338 := ⟨G.f.w586532, G.f.w524808, l.w057649, l.w051665, l.w176739, l.w751528⟩
  have lv := w668241 hM hd
  have w568345 : v080436 6 g M := lv.mono (by norm_num) le_rfl
  have w113447 := (go g M w568345).good
  have w841755 := b.w860498 g r M _ _ w113447
  obtain ⟨⟨w942810, md'⟩, -⟩ := b.w409611 g r M _ _ w113447
  obtain ⟨D, -⟩ := w775107 l.w556812 w841755 md'
  obtain ⟨-, w685942⟩ := w454670 G.f l.w057649 l.w051665 l.w176739 l.w751528 l.w556812 l.w207139 l.w735422 k.w705197 b.hB1 b.w860498 b.w409611 b.w946606 w959335 w113447 hM
    dvd_rfl D (sp g M w568345 r ⊥ D) h1 hN
  obtain ⟨-, w685942⟩ := w685942 V w246706
  have n : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨ω, w570428, w247127, w187560, w850106⟩ := z g M lv r δ (up (w982834 g r) (co M) (v081207 (M : ℚ)⁻¹) V)
    ⟨𝒢, fun P x => ⟨w475049 P x, fun _ => trivial⟩, Set.ext fun T => and_congr_right fun t => by
      rw [w951878]
      refine ⟨fun ⟨p, hp, w410163⟩ P x => ?_, fun h => ⟨v081207 (M : ℚ) T, ⟨(H.w772522 _ t).1, ?_⟩, ?_⟩⟩
      · obtain ⟨j, -, y⟩ := w475049 P x
        exact w398726 y w410163 (w310122 M p ▸ hp.2 P x)
      · rwa [w310122, w985158 (inv_mul_cancel₀ n)]
      · rw [w985158 (inv_mul_cancel₀ n)]; exact w906773 _⟩
  have sub : {W | w228282.w061664 (w982834 g r) (w575016 Γ) (w699632 Γ) V W} ⊆ (fun W' => v954721 (w166590 Γ)
      {p ∈ w982834 g r | v081207 (M : ℚ)⁻¹ p ∈ W'}) '' {W | w348806 M _ W} := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := w685942 W o; ⟨W', x, y.symm⟩
  refine ⟨(w247127.image _).subset sub, ((Set.ncard_le_ncard sub (w247127.image _)).trans (Set.ncard_image_le w247127)).trans
    (w187560.trans ((Nat.le_mul_self ω).trans w570428)), fun W o c => ?_⟩
  obtain ⟨-, w023185⟩ := w685942 W o
  obtain ⟨j, P, p1, p2, w042049, w182631⟩ := w977073 (x := fun T => co M T ∘ c) (w247127.subset (Set.sep_subset _ fun W' =>
    F.dim (w982834 g r) (F.w357546 (co M)) W' = w228282.dim (w982834 g r) (w575016 Γ) W))
    ((Set.ncard_le_ncard (Set.sep_subset _ _) w247127).trans w187560) fun W' h => by
      have := w850106 W' h.1
      rw [w018871.w293545, h.2] at this
      exact this c
  refine ⟨j, P, by exact_mod_cast p1.trans w570428, p2, w042049, fun T t => ?_⟩
  obtain ⟨W', w223984, y2, w501625⟩ := w023185 T t
  rw [w310122]; exact w182631 _ ⟨W', ⟨w223984, w501625⟩, y2⟩

theorem w325204 (G : w486896) (l : w326116) (k : w582045) (b : w920562) (w959335 : w588623) (go : w638137) (sp : w701412) (mu' : w224452) (z : w216983) :
    w727788 := by
  intro g n M hM hd Γ hN V w246706 δ 𝒢 w475049 w951878
  have H : v405338 := ⟨G.f.w586532, G.f.w524808, l.w057649, l.w051665, l.w176739, l.w751528⟩
  have w177911 := w410360 G.f.w586532
  have us := w892377 G.f l.w057649 l.w051665 l.w176739 l.w751528 l.w556812 l.w207139 l.w717386 l.w447628 l.w966735 b.hB1 b.w860498
  have lv := w668241 hM hd
  have w568345 : v080436 6 g M := lv.mono (by norm_num) le_rfl
  have w113447 := (go g M w568345).good
  have w841755 := b.w860498 g (n + 1) M _ _ w113447
  obtain ⟨⟨w942810, md'⟩, -⟩ := b.w409611 g (n + 1) M _ _ w113447
  obtain ⟨D₀, -⟩ := w775107 l.w556812 w841755 md'
  obtain ⟨D⟩ := mu' g M w568345 (n + 1) (w087680 n) w006807
  have s1 := sp g M w568345 _ _ D
  obtain ⟨P, hP⟩ := (l.w051665 g (n + 1)).2.1
  obtain ⟨w382967, -⟩ := w454670 G.f l.w057649 l.w051665 l.w176739 l.w751528 l.w556812 l.w207139 l.w735422 k.w705197 b.hB1 b.w860498 b.w409611 b.w946606 w959335 w113447 hM
    dvd_rfl D₀ (sp g M w568345 _ _ D₀) (Γ := P) (fun γ => (hP γ).1) fun γ h _ => (hP γ).2 h
  have w415444 := (w708926 w382967 D₀.w060384).2.1 (G.f.w913482 _ _ _ _ _ _ _ _ _ D₀.model (sp g M w568345 _ _ D₀)).1
  obtain ⟨c1, w685942⟩ := w003125 H w177911 l.w556812 G.f l.w207139 k.w705197 b.hB1 b.w860498 b.w946606 w959335 us
    (w465689 H G.f.w075484 G.f.w519032 l.w556812 b.hB1 b.w860498 w177911) w113447 hM dvd_rfl D s1 hN V w246706
  obtain ⟨-, 𝔶, w568236, v1, v2, v3, -⟩ := us g n M _ _ w113447 D
  have sY : D.w060384 (up (w982834 g (n + 1)) D.θ v458770 (v003294 g n)) := ⟨𝔶, w568236, v1, v2, v3⟩
  have w942729 := fun p (h : p ∈ v003294 g n) => (w276972 H w177911 h).1
  have c2 := w594651 (s1.sub _ sY).1.1 c1
  have st : ∀ W, F.v556251 (w982834 g (n + 1)) D.w357546 W → ∀ p ∈ v003294 g n, ∀ t, v458770 p + v276023 g n t ∈ W ↔ v458770 p ∈ W :=
    fun W c p hp t => w418514 c (w942729 p hp) (w192593 H (w942729 p hp) t)
      ((w511466 H l.w556812 D (w942729 p hp) (w192593 H (w942729 p hp) t)).2 ⟨1, one_mem _, t, (v834731 _).symm⟩)
  simp only [w142894, w634627] at w951878 ⊢
  have am : ∀ (x : w247873 g (n + 1) M → ℂ) β β', eval x (monomial β (1 : ℂ) - monomial β' 1) = 0 ↔ w544947 x β = w544947 x β' :=
    fun x β β' => by simp only [map_sub, eval_monomial, one_mul, sub_eq_zero, w544947]
  have w303567 : ∀ Q ∈ 𝒢 ∪ {Q | ∃ β β', v521223 g n M β β' ∧ Q = monomial β 1 - monomial β' 1},
      ∃ j ≤ δ + n + 1, Q.IsHomogeneous j := by
    rintro Q (h | ⟨β, β', x, rfl⟩)
    · exact (w475049 Q h).imp fun j y => ⟨by omega, y.2⟩
    · exact ⟨n + 1, by omega, (isHomogeneous_monomial _ x.1).sub (isHomogeneous_monomial _ x.2.1)⟩
  obtain ⟨ω, w570428, w247127, w187560, w850106⟩ := z g M lv (n + 1) (δ + n + 1) (up (w982834 g (n + 1)) D.θ v458770 V)
   ⟨_, fun Q x => ⟨w303567 Q x, fun _ => trivial⟩, by
    rw [w147086 H w177911 l.w556812 w841755 D (w042137 w246706)]
    refine Set.Subset.antisymm ?_ fun T h => ?_
    · rintro _ ⟨γ, a, _, ⟨p, hp, t, rfl⟩, rfl⟩
      have m := w192593 H (w942729 p (w042137 w246706 hp)) t
      refine ⟨H.w688049 ((w841755.mem γ).1 a).1 m, fun Q h => ?_⟩
      obtain ⟨j, -, y⟩ := w303567 Q h
      refine w398726 y (((w841755.mem γ).1 a).2 _ m) ?_
      rcases h with h | ⟨β, β', x, rfl⟩
      exacts [(w951878 p (w042137 w246706 hp) t).1 hp Q h, (am _ _ _).2 (x.2.2 p (w042137 w246706 hp) t)]
    · obtain ⟨p, hp, t, x⟩ := w978293 H w177911 b.hB1 h.1 (w841755.off T h.1).2 fun β β' x => (am _ _ _).1 (h.2 _ (Or.inr ⟨β, β', x, rfl⟩))
      obtain ⟨γ, a, y⟩ := w841755.sep _ (w192593 H (w942729 p hp) t) T h.1 (x ▸ w906773 _)
      exact ⟨γ, a, _, ⟨p, (w951878 p hp t).2 fun Q q => x ▸ h.2 Q (Or.inl q), t, rfl⟩, y⟩⟩
  rw [show δ + n + 1 + M + (n + 1) = δ + M + 2 * n + 2 by omega] at w570428
  have of := fun W => w636702 G l k b w113447 s1 w415444 c2 (W := W)
  have sub : {W | w228282.w061664 (v003294 g n) (w702185 Γ n) (w010729 Γ) V W} ⊆ (fun W' => v954721 (w842419 Γ)
      {p ∈ v003294 g n | v458770 p ∈ W'}) '' {W | w348806 M _ W} := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := w685942 W o; ⟨W', (of W' x).1, y.symm⟩
  refine ⟨(w247127.image _).subset sub, ((Set.ncard_le_ncard sub (w247127.image _)).trans (Set.ncard_image_le w247127)).trans
    (w187560.trans ((Nat.le_mul_self ω).trans w570428)), fun W o c => ?_⟩
  obtain ⟨-, w023185⟩ := w685942 W o
  obtain ⟨j, Q, p1, p2, w042049, w182631⟩ := w977073 (x := fun T => co M T ∘ c) (w247127.subset (Set.sep_subset _ fun W' =>
    F.dim (w982834 g (n + 1)) (F.w357546 (co M)) W' = w228282.dim (v003294 g n) (w702185 Γ n) W + 1))
    ((Set.ncard_le_ncard (Set.sep_subset _ _) w247127).trans w187560) fun W' h => by
      have := w850106 W' h.1
      rw [w018871.w293545, h.2] at this
      exact this c
  refine ⟨j, Q, by exact_mod_cast p1.trans w570428, p2, w042049, fun p hp t => ?_⟩
  obtain ⟨W', w223984, y2, w501625⟩ := w023185 p hp
  exact w182631 _ ⟨W', ⟨(of W' w223984).1, (w109388 G l k b w113447 w223984.1).2.trans (congrArg (· + 1) w501625)⟩,
    (st W' w223984.1.1 p (w042137 o.1.1 hp) t).2 y2⟩

theorem pass (G : w486896) (l : w326116) (k : w582045) (b : w920562) : w637745 := fun w959335 go al mu' z =>
  have sp : w701412 := fun g M h r 𝔲 D => (al g M h r 𝔲 D).1
  ⟨w531518 G l k b w959335 go sp z, w325204 G l k b w959335 go sp mu' z⟩
end w228282.v542856
