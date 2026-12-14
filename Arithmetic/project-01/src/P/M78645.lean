import P.M83250
import P.M92621
set_option autoImplicit false

noncomputable section
namespace w249175.P
open CategoryTheory AlgebraicGeometry w217432 w239205.T w242173.K w123946 w892023 w357067 w357067.w664428 Matrix Module Additive NumberField
open w439130.w611278 (w864268)

theorem w282520.v121055 {K : w186652} {A : w864268 K} {m : ℕ} {c : v106995 A m} (s : w329807 c) {a b : w779333 A.dim (8 * A.dim)}
    (ha : a ∈ s.Hom) (hb : b ∈ s.Hom) : a - b ∈ s.Hom := by
  obtain ⟨⟨N, h1⟩, h2⟩ := ha
  obtain ⟨⟨N', h3⟩, h4⟩ := hb
  refine ⟨⟨N - N', fun v => ?_⟩, fun v w573381 => sub_mem (h2 v w573381) (h4 v w573381)⟩
  obtain ⟨P, hP⟩ := s.w457948.sg.w867373
  have r : ∀ p q : w811617 (Fin (8 * A.dim)), v382633 (p - q) = v382633 p - v382633 q := fun p q => by ext <;> simp [v382633]
  rw [sub_mulVec, ← h1, ← h3, LinearMap.sub_apply, r, ← hP, map_sub]

theorem den (w661475 : w249175.w573538) (w738688 : w249175.w667884) (w886839 : w249175.w335341) (w031015 : w249175.w357499) (w715738 : w249175.w188430) (w342267 : w249175.w221024) (w074208 : w249175.w974965)
    (w648953 : w249175.w878822) (ind : w249175.w226838) (w051849 : w249175.w826379) (w763651 : w249175.w937554) (rat : w249175.w275580) : w249175.w277387 := by
  intro K _ A m c s hA B t lw ⟨n, n0, ge⟩
  obtain ⟨⟨L, hL⟩, T, _, x, τ, ρ, pt⟩ := w715738 _ s.e s.W s.κ s.ε s.θ s.w457948
  have w457948 := w763651 K A m c s T x τ ρ pt hA
  obtain ⟨ψ, e1, e2, -, w033666, w574061⟩ := w648953 K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ pt
  obtain ⟨c1, c2, -, -, w383179⟩ := (w074208 K A m c).2.2 s.y s.emb.w074208
  obtain ⟨u1, w780697⟩ := w886839 _ T _ s.k _ _ x _ τ w457948
  have w702372 : s.l ≠ 0 := s.un.iso.ne
  have sp := w342267 _ s.e s.W s.κ s.ε s.θ s.w457948 s.k s.fd.1 fun γ N n0 => (s.law γ N n0).imp fun U u => ⟨u.1, u.2.1, trivial⟩
  have fin := w282520.w621021 B _ _ _ _ _ _ _ finrank_pos s.fd.2 (w661475.1 4 5 _ _ (Nat.le_succ 4) le_rfl)
    (le_trans (le_add_left (Nat.succ_pos 65535)) (w661475.2.1 5 _)) (w738688 _ (Nat.pos_of_ne_zero hA)).1 t
  generalize (2 * finrank ℚ s.k) ^ ack 7 (8 * A.dim) = C at sp fin
  obtain ⟨⟨w617143, w020316⟩, w571971, ad, w942729⟩ := w282520.w170375 s.Hom F ⟨_, (e1 4).1⟩ fun a ha b hb =>
    ⟨w282520.v121055 s ha hb, (hF a ha).2.2.2.2.1 b hb⟩
  have hY : ∀ y : w779333 (8 * A.dim) (8 * A.dim), (w179820 s.W s.W C y ∧ ∀ l ∈ w829584 _, y l ∈ w829584 _) → y ∘ₗ ψ 4 ∈ s.Hom := fun y hy =>
    ⟨(w033666 C y hy.1).imp fun N h => h.1, fun a ha => hy.2 _ ((e1 4).1.2 a ha)⟩
  obtain ⟨S, hS⟩ : ∃ S : Set T, ∀ b, b ∈ S ↔ ∃ (y : w779333 (8 * A.dim) (8 * A.dim)) (P : w249175.v542217 A),
    (w179820 s.W s.W C y ∧ ∀ l ∈ w829584 _, y l ∈ w829584 _) ∧ c.v599583 P ≤ t ∧ b = F (y ∘ₗ ψ 4) (up A P) := ⟨setOf _, fun _ => Iff.rfl⟩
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
  obtain ⟨r1, r2⟩ := w780697 _ B S ((16 * C + 1) * max t 0) s.fd.2 lw (mul_nonneg C0 (le_max_right _ _)) (fun b hb => by
      obtain ⟨y, P, hy, hP, rfl⟩ := (hS b).1 hb
      obtain ⟨r1, r2⟩ := rat K A m c s T x τ ρ pt _ (hY y hy) _ C (hF _ (hY y hy)).1 (w033666 C y hy.1) P
      exact ⟨r1, r2.trans (mul_le_mul_of_nonneg_left (hP.trans (le_max_left _ _)) C0)⟩)
    fun b e p hp => w457948.dense b e p (by
      rintro _ ⟨a, rfl⟩
      exact hΓ.le (w824431 a) e p hp)
  exact ⟨r1.trans (fin r1), fun n a => (r2 n a).trans (fin r1)⟩

end w249175.P
