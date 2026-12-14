import P.M76984
import P.M71788
import P.M63009
import P.M86479

set_option autoImplicit false
noncomputable section

open MvPolynomial NumberField w341306 w341306.w618655 w675311.E w675311.B w675311.C
open Filter hiding map

namespace w675311.K.v893965

def v505362 (D : w704127) (k E : ℕ) : Prop := 0 < D.a ∧ D.n + 1 ≤ D.N → (∀ j, (D.G j).IsHomogeneous D.d) →
  (∀ e ≤ k, w568591 (D.N - (D.n + 1)) D.d e D.G) → w107962 k D.G → w721095 D.n D.d D.a D.e D.G →
  w960028 (w536605 D.y) (D.N - (D.n + 1)) D.e D.G → ∃ p ≤ k, ∃ τ : Fin p → ℂ, w138718 E k D.y τ ∧ w478210 D.n k D.G D.y τ

theorem all : w725441 → w557887 → w724312 → w356168 → w446166 → w579518 → w268638 → w217398 → E.v875870 v505362 := by
  rintro o fb w648733 ii w589363 w249014 bi w072722 ⟨s, N, n, d, a, b, e, T, G, y, g⟩
  by_cases h1 : ∀ k, w568591 (N - (n + 1)) d k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h1
    exact ⟨k, fun _ _ _ h => (hk (h k le_rfl)).elim⟩
  by_cases h2 : ∀ k, w107962 k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h2
    exact ⟨k, fun _ _ _ _ h => (hk h).elim⟩
  by_cases h3 : (0 < a ∧ n + 1 ≤ N) ∧ (∀ j, (G j).IsHomogeneous d) ∧ w721095 n d a e G ∧ w960028 (w536605 y) (N - (n + 1)) e G
  swap
  · exact ⟨0, fun _ p q _ _ r t => (h3 ⟨p, q, r, t⟩).elim⟩
  obtain ⟨⟨a0, hN⟩, hG, gt, rc⟩ := h3
  have w942729 := (o.w029661 N d ℂ _ G hG _).2 h1
  have pr := (ii N d ℂ _ G hG _ w942729).2 h2
  have fa : w128340 n d 0 0 G := ⟨hG, w942729, 0, (o.w663973 N d ℂ _ G hG n 0 0 0 hN w942729).1 ⟨fun _ _ => 1,
    fun _ _ => by simpa using isHomogeneous_one (Fin N) ℂ, fun x _ => ⟨⟨⟨n, hN⟩, Fin.elim0, by simp⟩,
      fun _ _ _ _ _ _ => by simp⟩⟩⟩
  obtain ⟨K, _, _, _, z, rfl, top⟩ := w341306.w618655.w182288.gen y
  have sub : ∀ O : Set K, 0 ∈ O → (∀ i, z i ∈ O) → w536605 (algebraMap K ℂ ∘ z) ⊆ algebraMap K ℂ '' O := fun O w702372 l => by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨0, w702372, map_zero _⟩, ⟨z i, l i, rfl⟩]
  obtain ⟨G₀, rfl, hG₀⟩ := w933254.v105279 (algebraMap K ℂ) G
    (fun j α => Set.image_subset_range _ _ (sub Set.univ trivial (fun _ => trivial) ((rc.1 j).2 α))) hG
  obtain ⟨φ, hφ⟩ := w933254.lift (K := K)
  have f₀ := w933254.w002935 o.w911034 _ G₀ hG₀ fa
  obtain ⟨R, _, _, x, g₀, t₀, ge⟩ := o.w181810 N n d K _ G₀ f₀ (w933254.v780494 o.field o.gen φ _ (by rwa [w933254.w128421, hφ]))
  obtain ⟨pt, -, -, ex⟩ := o.w689634 N d K R _ G₀ x hG₀ g₀
  obtain ⟨R₁, _, _, j₁, l₁⟩ := (ex _ (algebraMap K (AlgebraicClosure K))).1
  obtain ⟨R₂, _, _, j₂, l₂⟩ := (ex ℂ (algebraMap K ℂ)).1
  obtain ⟨g₂, -, q₂⟩ := (ex ℂ _).2 R₂ j₂ ge l₂
  obtain ⟨w, hw⟩ := w933254.v042171 (l₂.2.2.trans t₀)
  obtain ⟨D, hD⟩ := (o.w676138 ℂ R₂ (o.w689634 N d ℂ R₂ _ _ _ hG g₂).2.1 (Fin n) w hw).1.exists
  obtain ⟨p, m, τ, π, w674330, w399631, w514551, w532452⟩ := fb N n d K R R₁ _ _ z G₀ x j₁ top f₀ pt t₀ ge
    (q₂.1 (w648733 N n d ℂ R₂ _ _ _ w D fa g₂ hD a e a0 gt)) l₁
  obtain ⟨M, f, w085608, fr⟩ := w589363 K p m {Set.range z} τ π (IntermediateField.fg_def.2 ⟨_, Set.finite_range z, top⟩)
    (Set.finite_singleton _) (fun T q => by rw [q]; exact ⟨Set.finite_range z, top⟩) w674330 w399631 fun O hO => by
      have h := w532452 O hO
      rw [show {u | (∀ i, z i ∈ O) ∧ w206144 (N - (n + 1)) O G₀ → O.valuation u = 1} =
        {u | (∀ i, z i ∈ O) → O.valuation u = 1} from Set.ext fun u => ⟨fun k l => k ⟨l,
          (w072722.1 N _ e K ℂ _ _ G₀).2 O _ (sub O O.zero_mem l) rc⟩, fun k l => k l.1⟩] at h
      simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using h
  have c1 := w249014 _ K p M z τ f top w674330 w085608 fun O q => by
    simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O q
  have c2 := bi N n d p _ K R₁ _ φ z τ (w910061 _ G₀) _ top (fun j => (hG₀ j).map _) ((ex _ _).2 R₁ j₁ ge l₁).1 (l₁.2.2.trans t₀) w514551
  rw [w933254.w128421, ← Function.comp_assoc, ← Function.comp_assoc, ← RingHom.coe_comp, hφ] at c2
  obtain ⟨k, ⟨w456038, w475049⟩, w303567⟩ := ((c1.and c2).and (eventually_ge_atTop p)).exists
  exact ⟨k, fun E _ _ _ _ _ _ => ⟨p, w303567, _, ((o.transfer _ K ℂ _ E k p z).2 _).2 ⟨τ, rfl, w456038 E⟩, w475049⟩⟩


theorem w281695 : w725441 → w885549 → w356168 → w181619 → w207179 → w217398 → w429736 v505362 → w211366 := by
  rintro o ⟨cm, pm, hm⟩ ir ⟨E, pE, ch, w353116, hh⟩ ⟨w246440, pb, hb⟩ ⟨r1, ce, w855738, r2⟩ w590779
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((o.w382273 _ _).2 a b).1
  obtain ⟨cf, pf, hf⟩ := w590779 (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  obtain ⟨g, w605533, w894435, w553964⟩ := o.w464664 (fun u => (2 * u) ^ ch u)
    ((o.w382273 _ _).2 ((o.w382273 _ _).2 (Computable.const 2) Computable.id).2.1 w353116).2.2.1
  obtain ⟨e₀, p0, e0⟩ : ∃ e₀ : ℕ → ℕ, Computable e₀ ∧ ∀ σ, e₀ σ = ce (σ + σ + 1) :=
    ⟨_, w855738.comp (ad (ad .id .id) (.const 1)), fun _ => rfl⟩
  obtain ⟨s₁, p1, e1⟩ : ∃ s₁ : ℕ → ℕ, Computable s₁ ∧ ∀ σ, s₁ σ = σ + σ + cm σ + e₀ σ + e₀ σ :=
    ⟨_, ad (ad (ad (ad .id .id) pm) p0) p0, fun _ => rfl⟩
  obtain ⟨s₂, p2, e2⟩ : ∃ s₂ : ℕ → ℕ, Computable s₂ ∧ ∀ σ, s₂ σ = s₁ σ + cf (s₁ σ) + cf (s₁ σ) :=
    ⟨_, ad (ad p1 (pf.comp p1)) (pf.comp p1), fun _ => rfl⟩
  refine ⟨fun σ => w246440 (s₂ σ) * (g (s₂ σ) + 1), ((o.w382273 _ _).2 (pb.comp p2) (ad (w605533.comp p2) (.const 1))).2.1, ?_⟩
  intro σ N n d s M K _ _ G hσ M0 w097175 gt go
  have nN := ((o.w727006 N n K _).2 ((o.w727006 N n K _).1 d 0 0 w097175).1).2.2 inferInstance
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨e, le, y, rc, w983405⟩ := r2 (σ + σ + 1) N _ d (s + 1) M K G (by omega) M0 gt.1.1 go
  have w797114 := (r1 N _ e K ℂ _ φ G).1 _ rc
  rw [w536605, Set.image_insert_eq, map_zero, ← Set.range_comp] at w797114
  have fa := ((o.gen N K _ G).2.2.2 ℂ φ).2.2.2 n d 0 0 gt.1
  have w524794 := ((o.sat N K _).2.2.2.2.2.2 ℂ φ).2.2.2.2 n d 0 0 w097175
  rw [v342601.w729122 o] at w524794
  have pr : (v609327 (gen (w910061 φ G))).IsPrime := by
    obtain ⟨P, a, b, -⟩ := w097175.integral ℂ φ
    rwa [← v342601.w729122 o, ← show P = v609327 _ from Ideal.ext b]
  have ga : w721095 n d (cm σ) e (w910061 φ G) := by
    obtain ⟨w085608, R, _, _, x, g1, g2, w731638, w969539⟩ := gt
    obtain ⟨⟨R', _, _, j, w526082⟩, up⟩ := (o.w689634 N d K R _ G x w085608.1 g1).2.2.2 ℂ φ
    obtain ⟨a, -, b⟩ := up R' j w731638 w526082
    obtain ⟨z, hz⟩ := v342601.v042171 (w526082.2.2.trans g2)
    have := charZero_of_injective_algebraMap (algebraMap ℂ R').injective
    obtain ⟨D, hD⟩ := (o.w643805 ℂ R').2.1 n z hz.1
    refine (hm σ).2 N n d ℂ R' _ _ _ z D fa a ⟨(o.w689634 N d ℂ R' _ _ _ fa.1 a).2.1, hz, hD⟩ (by omega) w524794 (b.2 w969539) e fun l => ?_
    obtain ⟨q, -, u⟩ := w797114.2 l
    exact Ideal.mem_span_range_iff_exists_fun.2 ⟨q, u.symm⟩
  have a0 := e0 σ
  have a1 := e1 σ
  have a2 := e2 σ
  obtain ⟨k, w265582, h⟩ := hf (s₁ σ) ⟨s, N, n, d, cm σ, 0, e, ce (σ + σ + 1), w910061 φ G, φ ∘ y, 1⟩ ⟨show s + N + n + d + cm σ + 0 + e + ce (σ + σ + 1) ≤ s₁ σ by omega,
    fun j => (fa.1 j).totalDegree_le.trans (show d ≤ s₁ σ by omega)⟩
  obtain ⟨p, lp, τ, c1, c2⟩ := h ⟨(hm σ).1, nN⟩ fa.1 (fun e _ => (o.w029661 N d ℂ _ _ fa.1 _).1 fa.2.1 e)
    ((ir N d ℂ _ _ fa.1 _ fa.2.1).1 pr k) ga w797114
  obtain ⟨τ, rfl, w915672⟩ := ((o.transfer _ K ℂ φ _ k p y).2 τ).1 c1
  have l1 : (1 : ℝ) ≤ 1 + Real.log M + Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    linarith [Real.log_natCast_nonneg M, Real.log_intCast_nonneg (discr K)]
  have hτ := fun a => (hh (s₁ σ + k + k) k p M _ K y τ (by omega) lp M0 w915672 w983405 a).trans (mul_le_mul_of_nonneg_right
    (show ((2 * Module.finrank ℚ K : ℝ)) ^ ch (s₁ σ + k + k) ≤ ((2 * (s₁ σ + k + k)) ^ ch (s₁ σ + k + k) : ℕ) by
      exact_mod_cast Nat.pow_le_pow_left (by omega) _) (zero_le_one.trans l1))
  beta_reduce
  generalize 1 + Real.log M + Real.log |(discr K : ℝ)| = B at l1 hτ ⊢
  refine v342601.up (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (le_of_eq (by rw [Nat.cast_mul, mul_assoc]))
    (hb (s₂ σ) N n d k _ p K _ φ G y τ ((g (s₂ σ) + 1 : ℕ) * B) (by omega)
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.succ_pos _)) l1) gt c2 fun a => (hτ a).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((w553964 (s₁ σ + k + k)).trans (w894435 (show s₁ σ + k + k ≤ s₂ σ by omega))).trans (Nat.le_succ _))) (zero_le_one.trans l1)))


section
open w419881 w419881.w688233 w419881.w351627 w341306.w618655.w935852
attribute [local irreducible] w568591 w107962 w721095 w138718 w478210 v251885 w231743 w939442 w536605 w309431 w419881.w688233.w193074 w418122 w063846 w568236 v838904

theorem w590779 : w202431 → w940665 → w530796 → w119500 v505362 := by
  intro o gt bi Γ D k hs hN hn hd ha hb he hT hk hG hy hg E hE
  have K : w032377 := o.tow806945.tow032377
  have y := w616670 K hN
  have s1 : w417231 Γ fun z => (D z).s + 1 := w317951 K hs (w220534 1)
  have n1 : w417231 Γ fun z => (D z).n + 1 := w317951 K hn (w220534 1)
  have hc : w417231 Γ fun z => (D z).N - ((D z).n + 1) := w588168 K hN n1
  have w737277 := w616670 K s1
  have w568198 := w616670 K hT
  have a1 := w464246 K (w968726 K (w220534 1) ha) (w968726 K n1 hN)
  have sz := (o.w282105.1 Γ _ w568198).1 (fun z => (D z).y) hy
  have m := v653153 K Γ fun z => Fin ((D z).s + 1)
  have q := fun Z b w512847 hb => (o.w282105.1 (Γ.w899098 fun z => Fin ((D z).s + 1)) _ (w864074 K m y)).2 Z (fun z => (D z.1).G z.2) b w512847 hG hb
  have a2 := w379053 K w737277 (q (fun _ => Set.univ) (fun z => (D z.1).d) (w255218.w974364 K _) (w408590 K m hd :)).2.2.1
  have a3 := w590838.w664957 K hk (Φ := fun z e => w568591 ((D z).N - ((D z).n + 1)) (D z).d e (D z).G) fun Δ σ c e w681963 =>
    (o.w230339 Δ _ (w864074 K c w737277) (fun b => (D (σ b)).N) (fun b => (D (σ b)).G) (w408590 K c hN :) (w255218.w076372 K c (G := fun z => (D z).G) hG :)
      (fun b => (D (σ b)).N - ((D (σ b)).n + 1)) (fun b => (D (σ b)).d) e (w408590 K c hc :) (w408590 K c hd :) w681963).1
  have g := gt Γ _ w737277 (fun z => (D z).N) (fun z => (D z).G) hN hG (fun z => (D z).n) (fun z => (D z).d) fun z => (D z).a
  have w560602 := (g k hn hd ha hk).1
  have w531508 := (g (fun z => (D z).e) hn hd ha he).2
  have w142267 := w379053 K w737277 (q (fun z => w536605 (D z.1).y) (fun z => (D z.1).e)
    (pS K m (S := fun z => {u : Unit → ℂ | u () ∈ w536605 (D z).y}) sz :) (w408590 K m he :)).2.1
  have sg := (o.w076596.2 Γ _ w737277 (fun z => (D z).N) (fun z => (D z).G) hN hG).2 _ hc
  have w014643 := w597710 K w737277 (w917920 K (w354098 K w737277 hc) (w354098 K y hc))
  have a7 := w465623 K y (Φ := fun z l => v251885 (w536605 (D z).y) (D z).e (w939442 ((D z).N - ((D z).n + 1)) (D z).G) (X l ^ (D z).e)) fun Δ σ c l hl => by
    have p := o.w076596.1 Δ _ (w864074 K c y)
    have x := p.1 l hl
    exact o.w282105.2.1 Δ _ (w864074 K c w014643) (fun b => (D (σ b)).N) (fun b => w939442 ((D (σ b)).N - ((D (σ b)).n + 1)) (D (σ b)).G) (w408590 K c hN :)
      (w255218.w076372 K c (G := fun z => w939442 ((D z).N - ((D z).n + 1)) (D z).G) sg :) (fun b => w536605 (D (σ b)).y) (fun b => (D (σ b)).e)
      (fun b => X (l b) ^ (D (σ b)).e) (pS K c (S := fun z => {u : Unit → ℂ | u () ∈ w536605 (D z).y}) sz :) (w408590 K c he :)
      ((p.2.2.1 _ _ x x).2.2.2.1 (fun b => (D (σ b)).e) (w408590 K c he :))
  have w955566 := w106960 K hk (Φ := fun z p => ∃ τ : Fin p → ℂ, w138718 (E z) (k z) (D z).y τ ∧ w478210 (D z).n (k z) (D z).G (D z).y τ)
    fun Δ σ c p hp => w139685 K (w616670 K hp) (Φ := fun b τ => w138718 (E (σ b)) (k (σ b)) (D (σ b)).y τ ∧
      w478210 (D (σ b)).n (k (σ b)) (D (σ b)).G (D (σ b)).y τ) fun Θ ρ c' τ hτ => by
      have u := v879687 K c c'
      have v := w119351 K u (x := fun z => (D z).y) hy
      have p' := w408590 K c' hp
      exact w464246 K (o.w610128 Θ _ (w864074 K u w568198) (fun b => E (σ (ρ b))) (fun b => k (σ (ρ b))) (fun b => p (ρ b)) (fun b => (D (σ (ρ b))).y) τ (w408590 K u hE :)
        (w408590 K u hk :) p' v hτ) (bi Θ (fun b => D (σ (ρ b))) (fun b => k (σ (ρ b))) (w408590 K u hs :) (w408590 K u hN :) (w408590 K u hn :) (w408590 K u hd :)
        (w408590 K u ha :) (w408590 K u hb :) (w408590 K u he :) (w408590 K u hT :) (w408590 K u hk :) (w255218.w076372 K u (G := fun z => (D z).G) hG :) v
        (w119351 K u (x := fun z (w : Fin (D z).N × Fin (D z).N) => (D z).g w.1 w.2) hg :) (fun b => p (ρ b)) τ p' hτ)
  exact v694194 (v825352 K a1 (v825352 K a2 (v825352 K a3 (v825352 K w560602 (v825352 K w531508 (v825352 K (w464246 K w142267 a7) w955566)))))) fun _ => Iff.rfl

end

theorem w577406 (o : w725441) (f : w202431) (q : w858958) (w302158 : E.v587365) (fb : w557887) (w589363 : w446166) (w249014 : w579518)
    (ch : w181619) : w965656.w374723 :=
  have ga := q.gauge o
  have sz := q.w208361 o (w281695 o (q.w002549 o ga (q.w663125 o)) (q.w844190 o) ch (q.w585895 o) (q.w269352 o)
    (w302158 _ (w590779 f (q.w502118 f) (q.w157744 f)) (all o fb (q.w370895 o ga) (q.w844190 o) w589363 w249014 (q.w960577 o) (q.w269352 o))))
    (q.w911928 o)
  q.effective o sz (q.w327014 o sz) (q.w057566 o) (q.w645498 o) (q.w500150 o)

end w675311.K.v893965
