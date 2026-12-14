import P.M48317
import P.M78645
import P.M89645
set_option autoImplicit false

noncomputable section
namespace w249175.P
open CategoryTheory AlgebraicGeometry w217432 w239205.T w242173.K w123946 w892023 w357067 w357067.w664428 Matrix Module Additive NumberField
open w439130.w611278 (w864268)

theorem w341858 (w799927 : w249175.w533007) (w173253 : w249175.w944365) (mod : w249175.v824674) (w884758 : w249175.w214240) (w083820 : w249175.w233236) (w379032 : w249175.w383877) (inv : w249175.w763814)
    (iso : w249175.w007594) (w031015 : w249175.w357499) (w715738 : w249175.w188430) (w342267 : w249175.w221024) (w074208 : w249175.w974965) (w648953 : w249175.w878822) (ind : w249175.w226838) (w051849 : w249175.w826379)
    (w763651 : w249175.w937554) (rat : w249175.w275580) : w249175.w677804 := by
  intro K _ A m c s hA t ⟨n, n0, ge⟩
  obtain ⟨⟨L, hL⟩, T, _, x, τ, ρ, pt⟩ := w715738 _ s.e s.W s.κ s.ε s.θ s.w457948
  have w457948 := w763651 K A m c s T x τ ρ pt hA
  obtain ⟨ψ, e1, e2, -, w033666, w574061⟩ := w648953 K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ pt
  obtain ⟨c1, c2, -, -, w383179⟩ := (w074208 K A m c).2.2 s.y s.emb.w074208
  obtain ⟨L', G, eq, w012489, -⟩ := mod _ T _ s.k _ _ x _ τ w457948
  obtain ⟨u1, w780697⟩ := w884758 _ T x L' eq.w778835
  obtain ⟨Λ, u, H, ϑ, w992810, w279451, w115587⟩ := w083820 _ s.e s.W s.κ s.ε s.θ s.w457948 T x τ ρ pt
  obtain ⟨J, w630743, w367541⟩ := inv _ s.e s.W s.κ s.ε s.θ s.w457948 T x τ ρ pt
  have w702372 : s.l ≠ 0 := s.un.iso.ne
  have sp := w342267 _ s.e s.W s.κ s.ε s.θ s.w457948 s.k s.fd.1 fun γ N n0 => (s.law γ N n0).imp fun U u => ⟨u.1, u.2.1, trivial⟩
  have fin := w782477.w793081 _ _ _ _ _ _ _ finrank_pos s.fd.2 (ack_pos _ _) ((w799927 _).1 (Nat.pos_of_ne_zero hA)).1
    (ack_le_ack (Nat.le_succ 10) le_rfl) t
  generalize (2 * finrank ℚ s.k) ^ ack 7 (8 * A.dim) = C at sp fin
  obtain ⟨⟨w617143, w020316⟩, w571971, ad, w942729⟩ := w282520.w170375 s.Hom F ⟨_, (e1 4).1⟩ fun a ha b hb =>
    ⟨w282520.v121055 s ha hb, (hF a ha).2.2.2.2.1 b hb⟩
  have hY : ∀ y : w779333 (8 * A.dim) (8 * A.dim), (w179820 s.W s.W C y ∧ ∀ l ∈ w829584 _, y l ∈ w829584 _) → y ∘ₗ ψ 4 ∈ s.Hom := fun y hy =>
    ⟨(w033666 C y hy.1).imp fun N h => h.1, fun a ha => hy.2 _ ((e1 4).1.2 a ha)⟩
  obtain ⟨S, hS⟩ : ∃ S : Set T, ∀ b, b ∈ S ↔ ∃ (y : w779333 (8 * A.dim) (8 * A.dim)) (P : w249175.v542217 A),
    (w179820 s.W s.W C y ∧ ∀ l ∈ w829584 _, y l ∈ w829584 _) ∧ c.v599583 P ≤ t ∧ b = F (y ∘ₗ ψ 4) (up A P) := ⟨Set.ofPred _, fun _ => Iff.rfl⟩
  obtain ⟨Γ, hΓ⟩ := u1 (AddSubgroup.closure S)
  have w456038 : ∀ P, c.v599583 P ≤ t → ∀ y ∈ AddSubgroup.closure {y' | w179820 s.W s.W C y' ∧ ∀ l ∈ w829584 _, y' l ∈ w829584 _},
      y ∘ₗ ψ 4 ∈ s.Hom ∧ F (y ∘ₗ ψ 4) (up A P) ∈ AddSubgroup.closure S := fun P hP y hy => by
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact ⟨hY y hy, AddSubgroup.subset_closure ((hS _).2 ⟨y, P, hy, hP, rfl⟩)⟩
    | zero => rw [LinearMap.zero_comp, w020316]; exact ⟨w617143, zero_mem _⟩
    | add a b _ _ ha hb => rw [LinearMap.add_comp, (ad _ ha.1 _ hb.1).2]; exact ⟨(ad _ ha.1 _ hb.1).1, add_mem ha.2 hb.2⟩
    | neg a _ ha => rw [LinearMap.neg_comp, (w571971 _ ha.1).2]; exact ⟨(w571971 _ ha.1).1, neg_mem ha.2⟩
  have w475049 : ∀ i, ∀ R ∈ w249175.module {P | c.v599583 P ≤ t}, F (s.l • ψ i) (up A R) ∈ AddSubgroup.closure S := fun i R hR => by
    refine (AddSubgroup.closure_le (AddSubgroup.comap ((F (s.l • ψ i)).comp (up A)) (AddSubgroup.closure S))).2 ?_ hR
    rintro _ ⟨P, hP, f, hf, rfl⟩
    obtain ⟨a, y, -, a2, w223984, y2, w501625⟩ := w574061 f i hf
    obtain ⟨w087246, w105579⟩ := w456038 P hP y (sp y w223984 y2)
    have w822701 : y ∘ₗ ψ 4 = (s.l • ψ i) ∘ₗ a := w501625
    rw [w822701] at w087246 w105579
    rw [(hF _ (w942729 _ (e1 i).1 _).1).2.2.2.2.2 f a hf w087246 a2, ← (w051849 K A m c s f hf).2.2.1] at w105579
    exact w105579
  have w824431 : ∀ b, τ b ∈ Γ := fun b => by
    rw [e2 b, map_sum]
    refine sum_mem fun i _ => ?_
    have h1 := w942729 _ (w942729 _ (e1 i).1 s.l).1 n
    obtain ⟨w, hw⟩ := w282520.v964276 (ψ i) n0 w702372 (s.φ i b)
    have h2 := ((w031015 (w207321 A) _ _ s.y (x ∘ F (n • s.l • ψ i)) (RingEquiv.refl Q) (AddEquiv.refl _)
      (fun a => ⟨c1 a, (w457948.ext L hL).ne _⟩) c2 (hF _ h1.1).2.1 fun a => ⟨1, one_ne_zero, (one_smul Q (s.y a)).symm⟩).1 _).1
      (w383179 {R | n • R ∈ w249175.module {P | c.v599583 P ≤ t}} ge (s.π w))
    rw [← hw, ← (hF _ h1.1).2.2.1]
    refine hΓ.ge fun e p hp => h2 e p ?_
    rintro _ ⟨R, hR, rfl⟩
    refine hp _ (show F (n • s.l • ψ i) (up A R) ∈ AddSubgroup.closure S from ?_)
    rw [h1.2, AddMonoidHom.nsmul_apply, ← map_nsmul, ← map_nsmul]
    exact w475049 i _ hR
  have C0 : (0 : ℝ) ≤ 16 * C + 1 := by positivity
  have w353047 : ∀ b ∈ S, w878349 s.k (x b) ∧ w626589 (ht ∘ x) b ≤ (16 * C + 1) * max t 0 := fun b hb => by
    obtain ⟨y, P, hy, hP, rfl⟩ := (hS b).1 hb
    obtain ⟨r1, r2⟩ := rat K A m c s T x τ ρ pt _ (hY y hy) _ C (hF _ (hY y hy)).1 (w033666 C y hy.1) P
    exact ⟨r1, r2.trans (mul_le_mul_of_nonneg_left (hP.trans (le_max_left _ _)) C0)⟩
  have w629055 : ∀ b, b ∈ v510590 x (AddSubgroup.closure S) := fun b e p hp => w457948.dense b e p (by
    rintro _ ⟨a, rfl⟩
    exact hΓ.le (w824431 a) e p hp)
  have w839076 : ∀ b ∈ AddSubgroup.closure S, w878349 s.k (x b) := fun b hb => by
    induction hb using AddSubgroup.closure_induction with
    | mem b hb => exact (w353047 b hb).1
    | zero => exact w012489
    | add a b _ _ ha hb => exact (w780697 s.k eq.w824653 a b ha hb).1
    | neg a _ ha => rw [← zero_sub]; exact (w780697 s.k eq.w824653 0 a w012489 ha).2
  have w592866 : ∀ z, ∃ b, w443008 s.W b = z := fun z => s.w457948.sg.w867373.elim fun P hP => hP ▸ P.surjective z
  have w670006 : v568754 Λ u (AddSubgroup.closure S) := fun N hN => w782477.w006465 w992810.base.ker.1 N.mulVecLin.toAddMonoidHom hN fun b hb => by
    obtain ⟨y, P, hy, hP, rfl⟩ := (hS b).1 hb
    obtain ⟨y', w223984, y2⟩ := w782477.w111197 (W := s.W) (N := N) fun a ha => by
      obtain ⟨a', e⟩ := w592866 (N *ᵥ w443008 s.W a)
      exact ⟨a', (w279451.w502884 a').1 (by rw [e]; exact hN _ ((w279451.w502884 a).2 ha)), e⟩
    obtain ⟨N₀, h₀, -⟩ := hy.1
    obtain ⟨N₁, h₁⟩ := (hY y hy).1
    obtain ⟨w087246, w105579⟩ := w456038 P hP (y' ∘ₗ y) (sp _ ⟨N * N₀, fun a => (w223984 (y a)).trans (by rw [h₀, mulVec_mulVec])⟩
      fun l hl => y2 _ (hy.2 l hl))
    obtain ⟨z, hz⟩ := s.emb.base.w069986 (up A P)
    obtain ⟨v, w573381⟩ := w592866 (N₁ *ᵥ z)
    obtain ⟨v', hv'⟩ := w592866 (N *ᵥ w443008 s.W v)
    refine ⟨w443008 s.W v, _, w105579, (w279451.w779923 _ _).2 ((hF _ (hY y hy)).1 N₁ h₁ z _ v hz w573381), ?_⟩
    have := (w279451.w779923 _ _).2 ((hF _ w087246).1 (N * N₁) (fun a => (w223984 ((y ∘ₗ ψ 4) a)).trans (by rw [h₁, mulVec_mulVec])) z _ v' hz
      (by rw [hv', w573381, mulVec_mulVec]))
    rw [hv'] at this
    exact this
  obtain ⟨r1, r2⟩ := w173253 _ T _ s.k _ _ x _ τ w457948 _ S ((16 * C + 1) * max t 0) s.fd.2 (mul_nonneg C0 (le_max_right _ _))
    ((w379032 _ _ _ s.e Λ u H ϑ x w992810).1 _ (w782477.w075445 5 _ le_rfl)) w353047 w629055 fun σ =>
      iso _ T _ s.k _ _ x _ τ w457948 s.e _ Λ u H ϑ s.W ρ J _ σ w992810 w279451 w115587 w630743 w367541 w839076 w629055 w670006
  exact ⟨r1.trans (fin r1), fun n a => (r2 n a).trans (fin r1)⟩

end w249175.P
