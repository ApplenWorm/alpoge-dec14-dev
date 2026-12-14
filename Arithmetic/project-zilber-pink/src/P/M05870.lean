import P.M74800
import P.M08782

set_option autoImplicit false
noncomputable section
namespace w837530.E
open Matrix Complex w581521 w581521.L w175273 w399838.K w399838.w060607 Set
open w175273.S hiding w946320 w704041
open w399838 (w524132 A w123946 w436018 w265480 w733626 w224615 w599178)
open w810138 (v804937)
open w228282 (v602622 w819929 w907858 w781981 w982834)
variable {n m g r i j a b R : ℕ} {D : w194980 n} {F : ℕ → ℕ}

theorem v602423 (l : v804937) (M : w819929) (w654583 : w907858) (w882884 : w781981) {y₀ v₀ s₀} (h : v229830 D y₀) (w573381 : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2) {L' : w148367 m} {α β}
    (A : v393366 D L' α β) (k : w886607 D g r) (S : v405171 D k.χ) (p : ∀ j, w175273.S.w704041 D y₀ (v508012 ℝ (k.χ j))) {w878712 E ρ π e sg pr μ₀}
    (o : v202846 D μ₀ = v202846 D (w539019 D y₀ v₀ s₀)) : ∃ ε : v200799 D μ₀ r ⟨⟨m, L', _, A.w715738 h⟩, w878712, E, ρ, π, e, sg, pr⟩ (D.u.map (k.s ℚ)),
      ε.ρ = k.ρ ℚ M ∧ ε.α = α := by
  have c : ∀ x i j, k.ρ ℚ M x (w228282.w694113 g r (.inl i)) (w228282.w694113 g r (.inr (.inr j))) = (w246276 ℚ (k.E j) *ᵥ x) i := fun x i j => by
    simp [w886607.ρ, w886607.ρ₀, v602622, w228282.w683382, w886607.v]
  have c' : ∀ (v : Fin r → w295602 n ℚ), (fun i => ∑ j, k.ρ ℚ M (v j) (w228282.w694113 g r (.inl i)) (w228282.w694113 g r (.inr (.inr j)))) =
      ∑ j, w246276 ℚ (k.E j) *ᵥ v j := fun v => funext fun i => by simp only [c, Finset.sum_apply]
  refine ⟨⟨k.ρ ℚ M, α, fun μ => Classical.epsilon fun x =>
    x ∈ w982834 g r ×ˢ w581521.v202846 L' (w246276 ℝ α *ᵥ y₀) ∧ v337716 x.2 = I • w246276 ℂ α *ᵥ μ ∧ w228282.w779923 x.1 = (2 * I) • k.ρ ℂ M μ, ⟨?_, fun B => ?_⟩,
    fun x => ⟨?_, A.hom x, k.w110904 M (w851052 h) x⟩, ⟨A.v301926, k.inj S M A h, ?_, fun x q => (A.w708359 (R := ℚ) q).1⟩, fun μ x => ?_,
    ⟨mapsTo_univ _ _, fun u a v b q => funext fun j => ?_, fun u _ => ⟨_, fun j => k.w567507 u, (c' _).trans (k.v814383 u)⟩⟩, fun s q d i => ?_⟩, rfl, rfl⟩
  · rintro _ ⟨x, -, rfl⟩
    exact isSymm_diagonal _
  · rw [(M g r).2.2.1]
    exact ⟨fun ⟨_, ⟨x, a, b⟩, d⟩ => ⟨x, a, by rw [d, ← b, k.w468430 M (D.low a)]⟩, fun ⟨x, a, b⟩ => ⟨_, ⟨x, a, rfl⟩, b.trans (k.w468430 M (D.low a))⟩⟩
  · exact (((M g r).2.1 ℚ _ _).2 ⟨_, _, _, k.w900765 (w851052 h) x, isSymm_diagonal _, rfl⟩).imp_right fun q => ⟨_, q⟩
  · rw [eq_neg_iff_add_eq_zero, ← map_zero (k.ρ ℚ M), ← one_smul ℚ (w228282.v599993 g r), ← w457702 D.w, k.w431059, w228282.v599993,
      ((M g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    refine (k.w640841 M).2 ⟨(k.w780071 (R := ℚ) S).imp_right fun q => ?_, ?_⟩
    · rw [w172778, q]; simp [w731930]
    · simp [w899749 w579066, k.w661122 S]
  · have := k.rel (μ := μ) S M A h l w654583 w882884 p w573381 hs
    rw [o, show ∑ i, μ i • w228282.toC (k.ρ ℚ M (Pi.single i 1)) = _ from k.w638927 M μ]
    refine ⟨fun q => q.2 ▸ Classical.epsilon_spec (this.1 q.1), fun q => ⟨this.2 ⟨x, q⟩, ?_⟩⟩
    have q' := Classical.epsilon_spec (this.1 (this.2 ⟨x, q⟩))
    exact Prod.ext (w399674 l M w654583 w882884 q.1.1 q'.1.1 (q.2.2.trans q'.2.2.symm))
      (funext fun i => ofReal_injective (congrFun (q.2.1.trans q'.2.1.symm) i))
  · simpa [mulVec_sum, k.w748142, w452417 (a j), w452417 (b j), -mulVec_mulVec] using
      congrArg (w246276 ℚ (k.F j) *ᵥ ·) ((c' u).symm.trans (q.trans (c' v)))
  · obtain ⟨-, w⟩ | ⟨-, -, N, p⟩ := S
    · rw [← (w730162 q).2.2, (w899749 (v887234 w s)).2.2]; rfl
    obtain ⟨j, j', p⟩ := p i
    have t : ∀ j, ∃ z : ℤ, 2 * (2 * k.χ j ⬝ᵥ s) = z := fun j => ⟨_, (Rat.coe_int_num_of_den_eq_one (by
      simpa [k.w468430 M q, v602622, w228282.w683382, w886607.s, w730162 q, w457702] using d (w228282.w694113 g r (.inr (.inl j))) (w228282.w694113 g r (.inr (.inr j))))).symm⟩
    obtain ⟨z, a⟩ := t j
    obtain ⟨z', b⟩ := t j'
    rw [p s, a, b]
    exact_mod_cast Rat.den_intCast (N * (z - z'))
theorem w283641 (g : w265480 F) (B : w524132 R) (k : ℕ) (h : j + 9 * i ≤ 9 * k := by omega) : A j ((w601798 g B).v836415 i) ≤ (w601798 g B).v836415 k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : i ≤ k)
  exact (w349825 g (by omega) _).trans (Function.iterate_add_apply F m i R).ge
theorem w763140 {K β : Type} [Field K] [w399838.v405338 K β] {x : β} (h : w436018 K a x) (l : a ≤ b) : w436018 K b x := fun j => w758391 (h j) l
theorem w999189 {σ τ : Type} {α : Matrix σ τ ℚ} (h : w599178 a α) (l : a ≤ b) : w599178 b α := fun i j => w758391 (h i j) l
theorem w227704 {L : w148367 n} (h : w399838.v721114 L a) (l : a ≤ b) : w399838.v721114 L b := ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Nat.cast_le.2 l)⟩
theorem w899648 {D : w063846} (h : w224615 D a) (l : a ≤ b) : w224615 D b := ⟨h.1.trans l, w227704 h.2.1 l, w763140 h.2.2 l⟩
theorem w128656 {B : w892357 g} (h : w753068 B a) (l : a ≤ b) : w753068 B b := ⟨w899648 h.1 l, w899648 h.2.1 l, w899648 h.2.2.1 l, fun i => w999189 (h.2.2.2 i) l⟩
theorem w314846 {x : w295602 n ℚ} (h : w384056 a x) (l : a ≤ b) : w384056 b x := fun i => ⟨(h i).1.trans l, (h i).2.trans l⟩
theorem w764746 {x : w295602 n ℚ} (h : w384056 a x) : w436018 ℚ a x := fun i => w718058 (h i.1).1 (h i.1).2
theorem w478434 (h : v721114 D a) (l : a ≤ b) : v721114 D b := ⟨h.1.trans l, (w227704 ⟨h.1, h.2.1⟩ l).2, w314846 h.2.2.1 l,
  h.2.2.2.trans (Submodule.span_mono fun _ q => ⟨q.1, w314846 q.2 l⟩)⟩
theorem w923927 {μ₀} {B : w892357 g} {𝔲} {e : v200799 D μ₀ r B 𝔲} (h : w350125 e a) (l : a ≤ b) : w350125 e b :=
  ⟨w478434 h.1 l, h.2.1.trans l, w128656 h.2.2.1 l, w999189 h.2.2.2.1 l, fun i => w999189 (h.2.2.2.2.1 i) l, h.2.2.2.2.2.trans
    (Submodule.span_mono fun _ q => ⟨q.1, q.2.imp fun _ q => ⟨fun i j => (q.1 i j).trans (Nat.cast_le.2 l), q.2⟩⟩)⟩
theorem v276258 {s : Sc} (h : v721114 D a) (l : a ≤ s.R) : w812906 s D.L 0 ∧ w779472 ℚ s D.w 0 := ⟨⟨w227704 ⟨h.1, h.2.1⟩ l⟩, ⟨w763140 (w764746 h.2.2.1) l⟩⟩

theorem w244175 (x : w481439) (γ : w265480 F) (w253539 : w399838.w279962 F) (w678970 : w665131 F) : w656155 (w733626 F) := by
  rintro n D _ ⟨y₀, v₀, s₀, h₀, w573381, hs, rfl⟩ R B w942729
  obtain ⟨s, e⟩ : ∃ s, s = w601798 γ B := ⟨_, rfl⟩
  have st : ∀ {j i} k, j + 9 * i ≤ 9 * k → A j (s.v836415 i) ≤ s.v836415 k := fun k l => e ▸ w283641 γ B k l
  have w592866 : ∀ i, F (s.v836415 i) = s.v836415 (i + 1) := fun i => e ▸ ((w601798 γ B).v639272 i).symm
  rw [show w733626 F R = s.v836415 99 from e ▸ rfl]
  replace w942729 : ∀ i, v721114 D (s.v836415 i) := fun i => w478434 w942729 (e ▸ (w601798 γ B).up (i := 0))
  clear e
  have := fun i => (v276258 (s := w975141 (s.w774495 i)) (w942729 i) le_rfl).1
  have := fun i => (v276258 (s := w975141 (s.w774495 i)) (w942729 i) le_rfl).2
  obtain ⟨m, L', α, β, a, ⟨c1⟩, ⟨c2⟩⟩ := w985551 (s := w975141 (s.w774495 0)) (D := D)
  replace c1 := w227704 c1 (st 7 (by omega))
  replace c2 := w763140 c2 (st 8 (by omega))
  obtain ⟨_, o, w915672⟩ := w253539 m L' _ (s.w774495 7) c1 _ (a.w715738 h₀)
  obtain ⟨y, q, rfl, -⟩ := a.w069986 h₀ o
  have h := w686899.v451400 q
  rw [w592866] at w915672
  have : w779472 ℚ (w975141 (s.w774495 8)) α 0 := ⟨c2⟩
  have : w779472 ℝ (w975141 (s.w774495 8)) (w246276 ℝ α *ᵥ y) 0 := ⟨w915672⟩
  have : w779472 ℝ (w975141 (s.w774495 15)) y 0 := ⟨w763140 (w040275 (s.w774495 8) h a) (st 15 (by omega))⟩
  obtain ⟨r, w072722, χ, p, S, w905775⟩ := w688329 (s.w774495 15) h
  replace w905775 := w763140 w905775 (st 20 (by omega))
  have : w219439 s n 0 := ⟨(w942729 0).1⟩
  have : w219439 s r 1 := ⟨w072722.trans (o097893 s _ _)⟩
  obtain ⟨_, _⟩ := v276258 (s := v940888 0 (s.w774495 20)) (w942729 20) le_rfl
  have : w219439 (v940888 0 (s.w774495 20)) r 0 := ⟨o097893 s _ 20⟩
  have : w779472 ℚ (v940888 0 (s.w774495 20)) χ 0 := ⟨w905775⟩
  obtain ⟨g, w733344, k, rfl, w383179⟩ := v425776 (s := v940888 0 (s.w774495 20)) h χ p
  have : w219439 s g 2 := ⟨w733344.trans (o097893 s _ _)⟩
  have : w219439 (w975141 (s.w774495 22)) g 0 := ⟨o097893 s _ 22⟩
  have : w219439 (w975141 (s.w774495 22)) r 0 := ⟨o097893 s _ 22⟩
  have : w779472 ℚ (w975141 (s.w774495 22)) k.χ 0 := ⟨w763140 w905775 s.up⟩
  have : ∀ j, w779472 ℚ (w975141 (s.w774495 22)) (k.F j) 0 := fun j => ⟨w763140 (w383179 j).1.al ((w289634 4 _ _).trans
    ((ack_le_ack (by omega) (o097893 s (s.v836415 20 + (20 * (r * n) + 20)) 21)).trans (st (j := 1) 22 (by omega))))⟩
  have w550517 := w618932 (s := w975141 (s.w774495 22)) k fun j => (w383179 j).2
  obtain ⟨⟨_, w878712, E, ρ, π, e, sg, pr⟩, rfl, w537118⟩ := w678970 g ⟨m, L', _, a.w715738 h⟩ _ (o097893 s _ 8) ⟨s.w774495 8, w227704 c1 s.up, w915672⟩
  obtain ⟨ε, e1, e2⟩ := v602423 x.G.f.w079153 x.l.w057649 x.l.w176739 x.l.w751528 h w573381 hs a k S p (sg := sg) (pr := pr)
    (connectedComponentIn_eq ((w176196 h₀ w573381 hs).2 ⟨y, q, _, w573381, _, hs, rfl⟩))
  have := fun i : Fin n => (inferInstance : w779472 ℚ (w975141 (s.w774495 22)) (Pi.single i 1 : w295602 n ℚ) 1)
  refine ⟨g, r, _, _, ε, w942729 _, o097893 s _ _, w128656 w537118 ((w592866 8).trans_le s.up), fun i j => (congrArg (w123946 _ <| · i j) e2).mpr (w758391 (c2 (i, j, ())) s.up),
    fun i => (congrArg (fun f : _ →ₗ[ℚ] _ => w599178 _ (f _)) e1).mpr (w999189 (w550517 _).2 (st 99 (by omega))),
    Submodule.map_le_iff_le_comap.2 ((w942729 22).2.2.2.trans (Submodule.span_le.2 fun z o => ?_))⟩
  have : w779472 ℚ (w975141 (s.w774495 22)) z 1 := ⟨w763140 (w764746 o.2) (P.w214441 1 _)⟩
  have : w779472 ℚ s (k.s ℚ z) 26 := ⟨w763140 (w550517 z).1.al (st 26 (by omega))⟩
  choose c hc using fun i j => den v783589.w085240 (v599770 s 26 (q := k.s ℚ z i j))
  rw [SetLike.mem_coe, Submodule.mem_comap, ← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (s.v836415 26).factorial_ne_zero)]
  refine Submodule.subset_span ⟨Submodule.smul_mem _ _ ⟨z, o.1, rfl⟩, of c, fun i j => w273351 v783589.w085240 ?_, Matrix.ext hc⟩
  rw [of_apply, hc]
  exact v599770 s 99
end w837530.E
