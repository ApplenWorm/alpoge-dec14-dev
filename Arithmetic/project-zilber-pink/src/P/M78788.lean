import P.M24869
import P.M71895
import P.M51627

set_option autoImplicit false
noncomputable section
namespace w228282.v542856
open w810138 Matrix Complex MvPolynomial w056784 w056784.v542856
open w299695 (w524132 E w731930 Le w579519 w689939 w848451 w633640 w718892 w938564)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g n M : ℕ}

def v381367 (o : w570889 (n + 1)) : w570889 (n + 1) := if v821038 o 0 = 1 then some ⟨(0, 0), le_rfl⟩ else none
def w626790 (o : w570889 (n + 1)) (j : Fin n) : w570889 (n + 1) := if v821038 o j.succ = 1 then some ⟨(j.succ, j.succ), le_rfl⟩ else none
theorem w149935 (o : w570889 (n + 1)) : v821038 (v381367 o) 0 = v821038 o 0 ∧ ∀ j : Fin n, v821038 (v381367 o) j.succ = 0 := by
  unfold v381367
  split_ifs with h
  · exact ⟨by rw [h]; simp [v821038], fun j => by simp [v821038]⟩
  · exact ⟨((w276701 o 0).resolve_right h).symm, fun _ => rfl⟩
theorem w246058 (w747348 : w971503) {T : w300491 (g + (n + 1))} (h : T ∈ w982834 g (n + 1)) (o : w570889 (n + 1)) (c : w529675 g M) :
    co M T (v381367 o, c) = v892529 M (v918804 T) (fun i => w340883 T i 0 * v821038 o 0) c * w221971 (v542856.v665522 o 0 0 * w833695 T 0 0) := by
  rw [w210605 w747348 h]
  congr 2
  · funext i; simp [mulVec, dotProduct, Fin.sum_univ_succ, (w149935 o).1, (w149935 o).2]
  · simp [w532367, v542856.v665522, trace, mul_apply, Fin.sum_univ_succ, (w149935 o).1, (w149935 o).2]
theorem w711936 (H : v405338) (w747348 : w971503) {τ : w300491 g} (hτ : τ ∈ w499241 g) (v : w613553 g → ℝ) {y : Fin n → ℂ} (hy : ∀ j, y j ≠ 0) (t : ℂ)
    (o : w570889 (n + 1)) (c : w529675 g M) : co M (v749107 τ (w321856 n v) (w553964 y + t • single 0 0 1)) (o, c) =
      v892529 M τ (fun i => v i * v821038 o 0) c * w221971 (v542856.v665522 o 0 0 * t) * ∏ j, if v821038 o j.succ = 1 then y j else 1 := by
  rw [w210605 w747348 (H.v509008 hτ _ (w332747 y t)), H.w405555 hτ _ (w332747 y t), H.w760713 hτ _ (w332747 y t),
    H.w335392 hτ _ (w332747 y t), w683320 (α := fun j => if v821038 o j.succ = 1 then 1 else 0) (fun j => by
      rcases w276701 o j.succ with h | h <;> simp [v542856.v665522, h]) hy, mul_assoc]
  congr 2
  · funext i; simp [mulVec, dotProduct, w321856, Fin.sum_univ_succ]
  · simp only [pow_ite, pow_one, pow_zero]
theorem w634627 (p : w167165 g n) (t : ℂ) : w242912 p t = v458770 p + v276023 g n t := by
  have : (diagonal (Fin.cons t fun j => log (p.2.2 j) / (Real.pi * I)) : w300491 (n + 1)) = w553964 p.2.2 + t • single 0 0 1 := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [w553964, diagonal_apply, single_apply, (Fin.succ_ne_zero _).symm]
  simp only [w242912, this]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp [v458770, v276023, v394629, w321856]
theorem w433942 (H : v405338) {τ : w300491 g} (hτ : τ ∈ w499241 g) (v : w613553 g → ℝ) (y : Fin n → ℂ) (t : ℂ) :
    v458770 (τ, w443008 τ v, y) + v276023 g n t = v749107 τ (w321856 n v) (w553964 y + (v703851 τ v + t) • single 0 0 1) := by
  rw [w120287, v276023, ← H.w931863 hτ _ (w332747 y _), add_assoc, ← add_smul]
theorem w952067 {κ ι : Type} [Fintype ι] (x : κ → ℂ) (a : κ) (f : ι → κ) :
    w544947 x (Finsupp.single a 1 + ∑ j, Finsupp.single (f j) 1) = x a * ∏ j, x (f j) := by
  rw [w984128, w690937]; simp [w544947]
def v521223 (g n M : ℕ) (β β' : w247873 g (n + 1) M →₀ ℕ) : Prop := β.degree = n + 1 ∧ β'.degree = n + 1 ∧
  ∀ p ∈ v003294 g n, ∀ t, w544947 (co M (v458770 p + v276023 g n t)) β = w544947 (co M (v458770 p + v276023 g n t)) β'
theorem w978293 (H : v405338) (w177911 : w752158) (w747348 : w971503) {T : w300491 (g + (n + 1))} (h : T ∈ w982834 g (n + 1)) (off : ∀ o, ∃ c, co M T (o, c) ≠ 0)
    (hb : ∀ β β', v521223 g n M β β' → w544947 (co M T) β = w544947 (co M T) β') :
    ∃ p ∈ v003294 g n, ∃ t, co M T = co M (v458770 p + v276023 g n t) := by
  obtain ⟨c₀, h₀⟩ := off none
  have key : ∀ o c, co M T (o, c) = co M T (v381367 o, c) * ∏ j : Fin n, if v821038 o j.succ = 1 then
      co M T (some ⟨(j.succ, j.succ), le_rfl⟩, c₀) / co M T (none, c₀) else 1 := fun o c => by
    have := hb (Finsupp.single (o, c) 1 + ∑ _j : Fin n, Finsupp.single (none, c₀) 1)
      (Finsupp.single (v381367 o, c) 1 + ∑ j, Finsupp.single (w626790 o j, c₀) 1) ⟨by simp [add_comm], by simp [add_comm],
        fun p hp t => by
          obtain ⟨τ, hτ, v, y, hy, rfl⟩ := w054145 w177911 hp
          rw [w952067, w952067, w433942 H hτ, w711936 H w747348 hτ v hy _ o, w711936 H w747348 hτ v hy _ (v381367 o), mul_assoc _ (∏ _, _),
            mul_assoc _ (∏ _, _), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          simp only [v542856.v665522, of_apply, (w149935 o).1, (w149935 o).2, zero_ne_one, if_false, one_mul]
          refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
          unfold w626790
          split_ifs
          · rw [w707562 H w747348 hτ v hy, mul_comm]
          · rw [one_mul]⟩
    rw [w952067, w952067] at this
    rw [eq_div_of_mul_eq (Finset.prod_ne_zero_iff.2 fun _ _ => h₀) this, mul_div_assoc, ← Finset.prod_div_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    unfold w626790
    split_ifs
    exacts [rfl, div_self h₀]
  have hy : ∀ j : Fin n, co M T (some ⟨(j.succ, j.succ), le_rfl⟩, c₀) / co M T (none, c₀) ≠ 0 := fun j z => by
    obtain ⟨c, hc⟩ := off (some ⟨(j.succ, j.succ), le_rfl⟩)
    exact hc (by rw [key, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [z]; simp [v821038]), mul_zero])
  refine ⟨(v918804 T, w443008 (v918804 T) fun i => w340883 T i 0, _), ⟨h.2, hy⟩, w833695 T 0 0 - v703851 (v918804 T) fun i => w340883 T i 0,
    funext fun x => ?_⟩
  rw [w433942 H (τ := v918804 T) h.2, add_sub_cancel, w711936 H w747348 (τ := v918804 T) h.2 _ hy _ x.1 x.2, ← w246058 w747348 h, ← key]

def w224452 : Prop := ∀ g M, v080436 6 g M → ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (v974137 g r M 𝔲)
theorem w079754 (G : w486896) (l : w326116) (k : w582045) (b : w920562) (w959335 : w588623) (go : w638137) (sp : w701412) (mu' : w224452) (z : w133879) :
    w366806 := by
  intro g n M hM hd Γ hN V w246706
  have H : v405338 := ⟨G.f.w586532, G.f.w524808, l.w057649, l.w051665, l.w176739, l.w751528⟩
  have w177911 := w410360 G.f.w586532
  have us := w892377 G.f l.w057649 l.w051665 l.w176739 l.w751528 l.w556812 l.w207139 l.w717386 l.w447628 l.w966735 b.hB1 b.w860498
  have lv := w668241 hM hd
  have w568345 : v080436 6 g M := lv.mono (by norm_num) le_rfl
  have w113447 := (go g M w568345).good
  have w841755 := b.w860498 g (n + 1) M _ _ w113447
  obtain ⟨⟨w942810, md'⟩, -⟩ := b.w409611 g (n + 1) M _ _ w113447
  obtain ⟨D₀, e, d1, d2⟩ := w775107 l.w556812 w841755 md'
  obtain ⟨D⟩ := mu' g M w568345 (n + 1) (w087680 n) w006807
  have s1 := sp g M w568345 _ _ D
  obtain ⟨P, hP⟩ := (l.w051665 g (n + 1)).2.1
  obtain ⟨w382967, -⟩ := w454670 G.f l.w057649 l.w051665 l.w176739 l.w751528 l.w556812 l.w207139 l.w735422 k.w705197 b.hB1 b.w860498 b.w409611 b.w946606 w959335 w113447 hM
    dvd_rfl D₀ (sp g M w568345 _ _ D₀) (Γ := P) (fun γ => (hP γ).1) fun γ h _ => (hP γ).2 h
  obtain ⟨e1, e2⟩ := w672403 w382967 D₀.w060384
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
  simp only [w775451, w750689, w142894, w048724, w634627]
  refine ⟨⟨{Q | (∃ j, Q.IsHomogeneous j) ∧ ∀ T ∈ up (w982834 g (n + 1)) D.θ v458770 V, eval (co M T) Q = 0}, fun Q h => h.1,
    fun p hp t => ?_⟩, ?_⟩
  · rw [← w744000 w942729 c1 hp, ← st _ c2 p hp t]
    refine ⟨fun h Q x => x.2 _ h, fun h => by_contra fun x => ?_⟩
    obtain ⟨_, ⟨j, Q, w087246, -, rfl⟩, w105579, w358612⟩ := w756166 ((w844588 b w113447).1 c2).1 (w192593 H (w942729 p hp) t) x
    exact w358612 (h Q ⟨⟨j, w087246⟩, w105579⟩)
  rintro δ Dg w384056 h0 ⟨K, _, 𝒢, w456038, w475049, w951878⟩
  have am : ∀ (x : w247873 g (n + 1) M → ℂ) β β', aeval x (monomial β (1 : K) - monomial β' 1) = 0 ↔ w544947 x β = w544947 x β' :=
    fun x β β' => by simp only [map_sub, aeval_monomial, map_one, one_mul, sub_eq_zero, w544947]
  have w303567 : ∀ Q ∈ 𝒢 ∪ {Q | ∃ β β', v521223 g n M β β' ∧ Q = monomial β 1 - monomial β' 1},
      (∃ j ≤ δ + n + 1, Q.IsHomogeneous j) ∧ ∀ m, Height.logHeight₁ (Q.coeff m) ≤ w384056 * Module.finrank ℚ K := by
    rintro Q (h | ⟨β, β', x, rfl⟩)
    · exact ⟨(w475049 Q h).1.imp fun j y => ⟨by omega, y.2⟩, (w475049 Q h).2⟩
    · refine ⟨⟨n + 1, by omega, (isHomogeneous_monomial _ x.1).sub (isHomogeneous_monomial _ x.2.1)⟩, fun m =>
        le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ _)⟩
      classical
      simp only [coeff_sub, coeff_monomial]
      split_ifs <;> simp
  obtain ⟨ω, ⟨n1, w570428, -⟩, w247127, w187560, w850106⟩ := w961344 z lv D₀ e d1 d2 h0 w456038 w303567 (Z := up (w982834 g (n + 1)) D.θ v458770 V) (by
    rw [w147086 H w177911 l.w556812 w841755 D (w042137 w246706)]
    refine Set.Subset.antisymm ?_ fun T h => ?_
    · rintro _ ⟨γ, a, _, ⟨p, hp, t, rfl⟩, rfl⟩
      have m := w192593 H (w942729 p (w042137 w246706 hp)) t
      refine ⟨H.w688049 ((w841755.mem γ).1 a).1 m, fun Q h => ?_⟩
      obtain ⟨j, -, y⟩ := (w303567 Q h).1
      refine w398726 y (((w841755.mem γ).1 a).2 _ m) ?_
      rcases h with h | ⟨β, β', x, rfl⟩
      exacts [(w951878 p (w042137 w246706 hp) t).1 hp Q h, (am _ _ _).2 (x.2.2 p (w042137 w246706 hp) t)]
    · obtain ⟨p, hp, t, x⟩ := w978293 H w177911 b.hB1 h.1 (w841755.off T h.1).2 fun β β' x => (am _ _ _).1 (h.2 _ (Or.inr ⟨β, β', x, rfl⟩))
      obtain ⟨γ, a, y⟩ := w841755.sep _ (w192593 H (w942729 p hp) t) T h.1 (x ▸ w906773 _)
      exact ⟨γ, a, _, ⟨p, (w951878 p hp t).2 fun Q q => x ▸ h.2 Q (Or.inl q), t, rfl⟩, y⟩)
  rw [e2] at w247127 w187560 w850106
  have of := fun W => w636702 G l k b w113447 s1 w415444 c2 (W := W)
  have sub : {W | w228282.w061664 (v003294 g n) (w702185 Γ n) (w010729 Γ) V W} ⊆ (fun W' => v954721 (w842419 Γ)
      {p ∈ v003294 g n | v458770 p ∈ W'}) '' _ := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := w685942 W o; ⟨W', (of W' x).1, y.symm⟩
  refine ⟨(w247127.image _).subset sub, le_trans (by
    exact_mod_cast ((Set.ncard_le_ncard sub (w247127.image _)).trans (Set.ncard_image_le w247127)).trans w187560) n1, fun W o => ?_⟩
  obtain ⟨⟨W', x1, -, w862646⟩, w023185⟩ := w685942 W o
  refine ⟨fun c => ?_, ?_⟩
  · obtain ⟨j, Q, p1, p2, w042049, w182631⟩ := w977073 (x := fun T => co M T ∘ c) (w247127.subset (Set.sep_subset _ fun W' =>
      F.dim (w982834 g (n + 1)) (F.w357546 (co M)) W' = w228282.dim (v003294 g n) (w702185 Γ n) W + 1))
      ((Set.ncard_le_ncard (Set.sep_subset _ _) w247127).trans w187560) fun W' h => by
        have := (w850106 W' h.1).1
        rw [e1, h.2] at this
        exact this c
    refine ⟨j, Q, le_trans (by exact_mod_cast p1) w570428, p2, w042049, fun p hp t => ?_⟩
    obtain ⟨W', w223984, y2, w501625⟩ := w023185 p hp
    exact w182631 _ ⟨W', ⟨(of W' w223984).1, (w109388 G l k b w113447 w223984.1).2.trans (congrArg (· + 1) w501625)⟩,
      (st W' w223984.1.1 p (w042137 o.1.1 hp) t).2 y2⟩
  · obtain ⟨_, w223984, 𝔥, T, y2, w501625, rfl⟩ := (w850106 W' (of W' x1).1).2
    rw [(of W' x1).2] at w223984
    have cS := (s1.sub _ w223984.1.1).1.1
    have w822701 := v467137 w942729 cS (w223984.2 ⟨sY, x1.2.1.trans fun _ ⟨a, p, hp, x⟩ => ⟨a, p, w042137 w246706 hp, x⟩⟩)
    refine ⟨_, w862646 _ ⟨fun _ h => h.1, w822701.symm ▸ w223984.1.1⟩ (w822701.symm ▸ w223984), 𝔥, ω, n1, w501625, congrArg _ (Set.ext fun p =>
      and_congr_right fun hp => ?_)⟩
    rw [← st _ cS p hp 0, ← (((l.w556812 g _).2.2 T y2.1).2.2.1 𝔥 y2).2]
    refine ⟨fun ⟨γ, a, T', x, y⟩ => ⟨T', x, y ▸ ((w841755.mem γ).1 a).2 T' x.1⟩, fun ⟨T', x, y⟩ => ?_⟩
    obtain ⟨γ, a, w⟩ := w841755.sep T' x.1 _ (w192593 H (w942729 p hp) 0) y
    exact ⟨γ, a, T', x, w⟩
end w228282.v542856
