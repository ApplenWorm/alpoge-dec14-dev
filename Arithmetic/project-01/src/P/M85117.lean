import P.M48317
import P.M39338
import P.M07928
import P.M43933
set_option autoImplicit false

noncomputable section
namespace w249175.P
open CategoryTheory AlgebraicGeometry w217432 w239205.T w242173.K w123946 w892023 w357067 w357067.w664428 Matrix Module

theorem w093736.on {g : ℕ} {W : Matrix (Fin g) (Fin g) ℂ} (h : w421579 W) (z : Fin g → ℂ) : ∃ a, w443008 W a = z := by
  obtain ⟨a, b, h⟩ := w033409.w069986 W h.2 z
  exact ⟨(a, b), h⟩

theorem w093736.w750059 {g h C C' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} (sg : w421579 W) {ψ : w779333 g h} {y : w779333 h h} (p : w179820 Ω W C ψ) (q : w179820 W W C' y) :
    w179820 Ω W (C' * C) (y ∘ₗ ψ) := by
  obtain ⟨N, n1, w570428⟩ := p
  obtain ⟨M, m1, w066881⟩ := q
  refine ⟨M * N, fun a => by rw [← mulVec_mulVec, ← n1]; exact m1 _, fun a a' b b' i hb hb' => ?_⟩
  obtain ⟨c, hc⟩ := w093736.on sg (N *ᵥ w443008 Ω a)
  obtain ⟨c', hc'⟩ := w093736.on sg (N *ᵥ w443008 Ω a')
  have h1 := w066881 c c' b b' (by rw [hc', hc, i, mulVec_smul]) (by rw [hb, hc, mulVec_mulVec]) (by rw [hb', hc', mulVec_mulVec])
  rw [Nat.cast_mul, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left (w570428 a a' c c' i hc hc') (Nat.cast_nonneg _))

theorem w093736.w256766 (w661475 : w573538) (g : ℕ) (h : 0 < g) : 2 * (8 * g) ≤ ack 5 g :=
  ((w093736.w042391 g _ rfl).trans (w661475.2.2.1 0 g (g + 16) ((Nat.add_le_add_left (by norm_num) g).trans (w661475.2.1 0 g)))).trans (w661475.2.2.2.2.1 (0 + 1) (by norm_num) g h)

theorem w093736.w403806 (hul : w488032) {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G] {e : Q →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ} {x : G → I → Q} (F : w890150 e Λ u H ϑ x) {z : Fin g → ℂ} {a : G} (h : (z, a) ∈ u) :
    ∃ U : Submodule ℂ (Fin g → ℂ), (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) ∧ (∃ m : ℕ, m ≠ 0 ∧ ∃ l ∈ Λ, m • z - l ∈ U) ∧ ∀ n : ℕ, n ≠ 0 → ∀ l ∈ Λ, n • z - l ∈ U →
      ∀ p q, w929671 (fun m : ℤ => x (m • n • a)) (p * q) → w929671 (fun m : ℤ => x (m • n • a)) p ∨ w929671 (fun m : ℤ => x (m • n • a)) q := by
  have hu := fun Γ => hul g G e Λ u F.base I H x Γ ⟨⟨ϑ, F.w589363, F.ne, F.val⟩⟩
  obtain ⟨U, ⟨u1, w780697⟩, w382937⟩ := w093736.w382937 (e := e) (ϑ := ϑ) {U | (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) ∧ ∃ m : ℕ, m ≠ 0 ∧ ∃ l ∈ Λ, m • z - l ∈ U} (by
    obtain ⟨U, N, n0, r, t⟩ := hu ⊤
    exact ⟨U, r, N, n0, (t z a h).2 (AddSubgroup.mem_top a)⟩)
  refine ⟨U, u1, w780697, fun n n0 l hl hw p q hpq => ?_⟩
  have w821038 : (n • z - l, n • a) ∈ u := by
    have := u.sub_mem (u.nsmul_mem h n) ((F.base.ker.1 l).2 hl)
    rwa [Prod.smul_mk, Prod.mk_sub_mk, sub_zero] at this
  have v1 : ∀ p ∈ w093736.v413950 e ϑ U, w929671 (fun m : ℤ => x (m • n • a)) p := fun p hp m c => by
    obtain ⟨c₀, hc⟩ := F.val (m • (n • z - l)) (m • n • a) (u.zsmul_mem w821038 m)
    exact w093736.v037707 hc (F.ne _) (w093736.w258379.1 hp _ (zsmul_mem hw m)) c
  obtain ⟨U', N, w314287, r, t⟩ := hu (AddSubgroup.zmultiples (n • a))
  have v2 : ∀ p, w929671 (fun m : ℤ => x (m • n • a)) p → p ∈ w093736.v413950 e ϑ U' := fun p hp => w093736.v434556 F.w589363.diff r fun v w573381 k w450000 hk c => by
    obtain ⟨b, hb⟩ := F.base.tor v k w450000 hk
    obtain ⟨c₀, hc⟩ := F.val v b hb
    rw [hc, smul_smul]
    exact w093736.w884758 x _ (x b) ((t v b hb).1 w573381) (by rintro _ ⟨m, rfl⟩; exact hp m) _
  obtain ⟨l', hl', hw'⟩ := (t (n • z) (n • a) (u.nsmul_mem h n)).2 (AddSubgroup.mem_zmultiples _)
  have le := w382937 U' ⟨r, N * n, mul_ne_zero w314287 n0, l', hl', by rw [mul_smul]; exact hw'⟩ fun p hp => v2 p (v1 p hp)
  exact (w093736.v113605 F.w589363.diff (le (v2 _ hpq))).imp (v1 p) (v1 q)

theorem w312328 (w661475 : w249175.w573538) (hul : w249175.w488032) (ind : w249175.w226838) (w763651 : w249175.w937554) (rat : w249175.w275580) (w083820 : w249175.w233236) (fin : w249175.w383877) (w619158 : w249175.w942839) (tor : w249175.w804198) (w799927 : w249175.w533007) : w249175.w052703 := by
  intro w733344 K _ A m c s T _ x τ ρ w715738 w586492 ψ hψ f C hf w942729 P
  obtain ⟨Λ, u, H, ϑ, F, w279451, -⟩ := w083820 _ s.e s.W s.κ s.ε s.θ s.w457948 T x τ ρ w715738
  obtain ⟨N₁, n1⟩ := hψ.1
  obtain ⟨z₀, h₀⟩ := s.emb.base.w069986 (up A P)
  have w628036 : ∀ (ψ' : w779333 A.dim (8 * A.dim)) (f' : w249175.w207321 A →+ T) (N : Matrix _ _ ℂ), v658437 s ρ ψ' f' → (∀ a, w443008 s.W (v382633 (ψ' a)) = N *ᵥ w443008 s.X.Ω (v382633 a)) →
      (N *ᵥ z₀, f' (up A P)) ∈ u := fun ψ' f' N i h => by
    obtain ⟨b, hb⟩ := w093736.on w279451.sg (N *ᵥ z₀)
    rw [← hb]
    exact (w279451.w779923 b _).2 (i N h z₀ _ b h₀ hb)
  obtain ⟨U, u1, ⟨k, w450000, l, hl, hk⟩, w403806⟩ := w093736.w403806 hul F (w628036 ψ f N₁ hf n1)
  have w768235 : w443008 s.W '' w433119 (8 * A.dim) = Λ := Set.ext fun z => ⟨by rintro ⟨b, hb, rfl⟩; exact (w279451.w502884 b).2 hb, fun h => by
    obtain ⟨b, rfl⟩ := w093736.on w279451.sg z
    exact ⟨b, (w279451.w502884 b).1 h, rfl⟩⟩
  obtain ⟨n, C', y, N, n0, nb, w419095, w679534, w603554, w456038, w475049⟩ := w619158 _ s.e s.W s.κ s.ε s.θ s.w457948 s.k s.fd.1
    (fun γ M M0 => (s.law γ M M0).imp fun _ h => ⟨h.1, h.2.1, trivial⟩) U (by rw [w768235]; exact u1)
  have w559121 : N *ᵥ l ∈ Λ := by
    obtain ⟨b, rfl⟩ := w093736.on w279451.sg l
    have hb := (w279451.w502884 b).1 hl
    obtain ⟨a, rfl⟩ := w239205.T.w084821 (x := b) one_ne_zero (by rw [one_smul]; exact hb)
    rw [← w603554]
    exact (w279451.w502884 _).2 (w239205.T.w959501.2 (w679534 a (w239205.T.w959501.1 hb)))
  have e2 : ∀ a, w443008 s.W (v382633 ((y ∘ₗ ψ) a)) = (N * N₁) *ᵥ w443008 s.X.Ω (v382633 a) := fun a => by rw [← mulVec_mulVec, ← n1]; exact w603554 _
  have h2 : y ∘ₗ ψ ∈ s.Hom := ⟨⟨_, e2⟩, fun a h => w679534 _ (hψ.2 a h)⟩
  obtain ⟨G, hG⟩ := ind K A m c s T x τ ρ w715738
  obtain ⟨f', i'⟩ : ∃ f', v658437 s ρ (y ∘ₗ ψ) f' := ⟨_, (hG _ h2).1⟩
  have a' := w628036 _ f' _ i' e2
  rw [← mulVec_mulVec] at a'
  generalize N₁ *ᵥ z₀ = z at a' hk w403806
  have w590779 : IsOfFinAddOrder (f' (up A P)) := isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨k, Nat.pos_of_ne_zero w450000, F.base.ker.2 _ (by
    have q := w456038 _ hk
    rw [mulVec_sub, mulVec_smul] at q
    have := u.sub_mem (u.nsmul_mem a' k) ((F.base.ker.1 _).2 w559121)
    rwa [Prod.smul_mk, Prod.mk_sub_mk, q, sub_zero] at this)⟩
  have g1 := Nat.pos_of_ne_zero w586492
  have hB := tor w733344 _ T _ s.k _ _ x _ _ (w763651 K A m c s T x τ ρ w715738 w586492) ((fin _ _ T s.e Λ u H ϑ x F).1 _ (w093736.w256766 w661475 _ g1))
  have ho := w093736.v121985 (S := {a | w878349 s.k (x a) ∧ IsOfFinAddOrder a}) (a := f' (up A P)) (fun j => ⟨by
    rw [← map_nsmul, ← map_nsmul]
    exact (rat K A m c s T x τ ρ w715738 _ h2 f' _ i' (w093736.w750059 w279451.sg w942729 w419095) _).1, w590779.nsmul⟩) hB
  have w012489 := Nat.mul_pos w590779.addOrderOf_pos n0
  have w438683 := u.nsmul_mem a' (addOrderOf (f' (up A P)))
  rw [Prod.smul_mk, addOrderOf_nsmul_eq_zero] at w438683
  refine ⟨_, w012489, w093736.v952775 finrank_pos s.fd.2 ho nb (ack_le_ack (by norm_num : 7 ≤ 8) le_rfl) ((w799927 _).1 g1).1, w403806 _ w012489.ne' _ ((F.base.ker.1 _).1 w438683) ?_⟩
  rw [mul_smul, ← smul_sub, ← neg_sub]
  exact nsmul_mem (neg_mem (w475049 z)) _
end w249175.P
