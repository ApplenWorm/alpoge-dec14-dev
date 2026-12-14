import P.M90018

set_option autoImplicit false
noncomputable section
namespace w872523
open Matrix Module
open w810138.w645496 (w870640)
open Fintype (card)

structure w772755 : Prop where
  w647828 : w733392
  w030254 : w615041
  avg : w664723
  key : w369628
  w456092 : w000681
  w844389 : w687109
  tor : w804198
  sub : w456900
  w373349 : w721387
  iso : w007594
  ord : w453838
  num : w181703
  w641078 : w906669
  w125672 : w167898
  w314679 : w191386
  w375690 : w150023
  w496204 : w030980
  w783170 : w014681
  w672774 : w480319
  w362200 : w355281

variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {L : w911996 Γ ι} {L' : w911996 Γ κ}
  {X Y R h : ℕ} {k : w870640} {r : w409063 k →* Γ} {χ : Γ → w603599} {Δ : Subgroup Γ}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem v721114.mono {S : Set (Matrix κ ι ℤ)} (l : X ≤ Y) (s : v721114 X S) : v721114 Y S := fun _ m =>
  AddSubgroup.closure_mono (fun _ b => by exact ⟨b.1, fun i j => (b.2 i j).trans (Nat.cast_le.2 l)⟩) (s m)
theorem Order.mono {O : Subring (Matrix ι ι ℤ)} (l : X ≤ Y) (s : Order X O) : Order Y O :=
  ⟨s.1.mono l, s.2.imp fun _ => Exists.imp fun _ b => ⟨b.1, b.2.trans (Nat.cast_le.2 l)⟩⟩
theorem w194980.mono {x} (l : X ≤ Y) (s : w194980 (ι := ι) X x) : w194980 Y x :=
  ⟨s.1.mono l, fun i j => (s.2.1 i j).trans (Nat.cast_le.2 l), s.2.2.trans (Nat.cast_le.2 l)⟩
theorem v359527.mono (l : X ≤ Y) (s : v359527 L Δ X) : v359527 L Δ Y := fun L₁ i =>
  (s L₁ i).imp fun _ b => ⟨b.1.trans l, b.2⟩
theorem v166931.mono (l : X ≤ Y) : v166931 L Δ X → v166931 L Δ Y := fun ⟨γ, O, a, b⟩ => ⟨γ, O, a.mono l, b⟩
theorem w623878.mono {j : Matrix ι ι ℝ} (l : X ≤ Y) : w623878 j X → w623878 j Y := fun ⟨γ, j₁, E, a, b, c⟩ => ⟨γ, j₁, E, a, b, c.mono l⟩
theorem v463352.mono (l : X ≤ Y) (s : v463352 L L' Δ X) : v463352 L L' Δ Y := fun a =>
  let ⟨b, m, δ, c, d⟩ := s a; ⟨b, m, δ, c.trans l, d⟩
theorem v296077.mono {c} (l : X ≤ Y) (p : v296077 L L' r c X) : v296077 L L' r c Y :=
  ⟨fun Δ => (p.ord Δ).mono l, p.w375690.mono l, fun Δ => (p.iso Δ).mono l, p.w718030.imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩,
    fun n H s => let ⟨N, u, m, a, b, d⟩ := p.sub n H s; ⟨N, u, m, a, b.trans l, d⟩,
    fun n H s a b => p.w844389 n H s a (l.trans_lt b), fun n => (p.w373349 n).imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩,
    fun n => (p.tor n).imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩⟩
theorem w323364 : Hom L L' ⊥ = Hom (.w708695 L.j) (.w708695 L'.j) ⊥ := by
  ext a
  refine and_congr Iff.rfl (iff_of_true ?_ ?_) <;> intro s m <;> rw [Subgroup.mem_bot.1 m, map_one, map_one] <;> simp
theorem w571054.v663963 (i : w571054 L L') : w571054 (L.v663963 r) (L'.v663963 r) :=
  let ⟨a, T, m, b⟩ := i; ⟨a, T, ⟨m.1, fun s _ => m.2 (r s) trivial⟩, b⟩
theorem Sc.mono {h'} (s : Sc h R) (l : h' ≤ h) : Sc h' R := ⟨s.1, fun _ a => s.2 _ (a.trans l)⟩

namespace w772755
variable (o : w772755) (s : Sc h R) (f : FiniteDimensional ℚ k)
include o s f

theorem v537254 {L : w911996 (w409063 k) ι} (l : 4 * card ι ≤ h) (m : w704268 k L) :
    (∃ N ≤ w857491 18 R (finrank ℚ k), Proj (Hom (.w708695 L.j) (.w708695 L.j) ⊥) N) ∧ w623878 L.j (w857491 25 R (finrank ℚ k)) := by
  obtain ⟨τ, a, b⟩ := o.w362200 k ι L m
  obtain ⟨γ, 𝔥, c, d, e⟩ := o.w641078 _ R k τ (s.mono l) f a
  have q := (s.2 _ l).2.2
  have b' := (o.w314679 ι _ R 0 τ _ s.1 q b a.1).1 γ
  have x : Core _ _ := ⟨c, o.w125672 _ R _ _ 𝔥 s.1 q d e⟩
  have y := o.num.1 9 16 17 R _ (finrank ℚ k) s.1 (by omega) (by omega) le_rfl
  obtain ⟨N, n₁, n₂, -⟩ := (o.w314679 ι _ R _ _ _ s.1 q b' c.1).2 x
  exact ⟨⟨N, n₁.trans (o.num.1 4 17 18 R _ _ s.1 (by omega) (by omega) y), n₂⟩,
    (o.w375690 ι _ R _ _ _ (s.mono l) b' x).mono (o.num.1 24 17 25 R _ _ s.1 (by omega) (by omega) y)⟩

theorem v034729 (l : 4 * card ι ≤ h) (g : w767388 k r χ L) (Δ) : v359527 L Δ (w857491 19 R (finrank ℚ k)) := fun L₁ i => by
  obtain ⟨N, a, b⟩ := (o.v537254 s f l ((o.w672774 k ι ι _).1 _ i.v663963 g.w083164)).1
  obtain ⟨m, c, d⟩ := o.avg _ _ L₁ χ N Δ (((o.w647828 _ _ _ L₁ L).2.2.1 i).2.2 χ g.w455305) ((o.w030254 _ _ _ L₁ L).1 i g.w831843)
    (w323364 (L := L₁) (L' := L₁) ▸ b)
  have q := (s.2 _ l).2.2
  exact ⟨_, ((Nat.mul_le_mul_right N c).trans ((o.num.2.1 0 R N s.1).2.2 _ (by omega)).1).trans
    (o.num.1 1 18 19 R _ _ s.1 (by omega) (by omega) a), d⟩

omit s f in
theorem v078602 (g : w767388 k r χ L) (g' : w767388 k r χ L') (n : w496948 L L') (n' : w496948 L' L) : w767388 k r χ (L.v078602 L') :=
  let ⟨E, e⟩ := g.w455305; let ⟨E', e'⟩ := g'.w455305
  ⟨⟨_, (o.w647828 _ _ _ L L').2.2.2.2 χ E E' e e'⟩, (o.w030254 _ _ _ L L').2.1 g.w831843 n n' g'.w831843, o.w496204 k ι κ _ _ g.w083164 g'.w083164⟩

theorem w087910 (l : 8 * card ι ≤ h) (g : w767388 k r χ L) : Sub L (w857491 20 R (finrank ℚ k)) := o.sub _ _ L _ fun L₁ i => by
  have q := (s.2 _ l).2.2
  have a := o.v034729 s f (by rw [Fintype.card_sum]; omega) (o.v078602 g g g.w831843 g.w831843) ⊤
  have b := (o.w647828 _ _ _ L L).2.2.2.1 L L₁ (o.w647828 _ _ _ L L).2.1 i
  exact (o.iso _ _ _ L L₁ R _ χ ⊤ s.1 (by omega) g.w455305 (((o.w647828 _ _ _ L₁ L).2.2.1 i).2.2 χ g.w455305)
    fun L₂ c => a L₂ (((o.w647828 _ _ _ _ _).2.2.1 b).2.1 L₂ c)).mono (o.num.1 16 19 20 R _ _ s.1 (by omega) (by omega) le_rfl)

end w772755

theorem w505831 (o : w772755) : w836032 := by
  intro Γ ι κ _ _ _ _ _ L L' g R k r c χ l l' s f hc G G' n n'
  have q := (s.2 _ le_rfl).2.2
  have up : ∀ a < 59, w857491 a R (finrank ℚ k) ≤ w857491 60 R (finrank ℚ k) := fun a b =>
    o.num.1 a 0 60 R _ _ s.1 (by omega) (by omega) (o.num.2.1 0 R _ s.1).1
  have u := o.num.1 16 19 60 R _ (finrank ℚ k) s.1 (by omega) (by omega) le_rfl
  have e : 16 * g ≤ 32 * (g + 1) ^ 2 ∧ 8 * (card ι * card ι) ≤ 32 * (g + 1) ^ 2 := by
    have := Nat.mul_le_mul l l
    constructor <;> nlinarith
  have two := o.v034729 s f (by rw [Fintype.card_sum]; omega) (o.v078602 G G' n n')
  have w582664 : ∀ {μ : Type} [Fintype μ] [DecidableEq μ] {M : w911996 Γ μ}, Sub M (w857491 20 R (finrank ℚ k)) →
      Sub M (w857491 60 R (finrank ℚ k)) := fun p n H s =>
    let ⟨N, u, m, a, b, d⟩ := p n H s; ⟨N, u, m, a, b.trans (up _ (by omega)), d⟩
  have w044465 := (o.w030254 _ _ _ L L).2.2 ι
  refine ⟨fun Δ => (o.ord _ _ L R _ χ Δ s.1 (by omega) G.w455305 (o.v034729 s f (by omega) G Δ)).mono u,
    (o.v537254 s f (by omega) G.w083164).2.mono (up _ (by omega)),
    fun Δ => (o.iso _ _ _ L L' R _ χ Δ s.1 (by omega) G.w455305 G'.w455305 (two Δ)).mono u,
    o.w456092 _ _ _ L L' χ _ G.w455305 G'.w455305 (o.key _ _ _ _ _ ((two ⊤).mono (up _ (by omega)))),
    w582664 (o.w087910 s f (by omega) G), o.w844389 _ _ L χ _ G.w455305 (o.key _ _ _ _ _ ((o.v034729 s f
      (by rw [Fintype.card_sum]; omega) (o.v078602 G G G.w831843 G.w831843) ⊤).mono (up _ (by omega)))),
    o.w373349 _ _ L _ (w582664 (o.w087910 s f (by rw [Fintype.card_prod]; exact e.2)
      ⟨w044465.2 χ G.w455305, w044465.1 G.w831843, (o.w672774 k ι ι _).2 G.w083164⟩)),
    o.tor _ _ _ c _ G.w455305.choose_spec.1 (o.key _ _ _ _ _ fun L₁ i => ?_)⟩
  obtain ⟨N, a, b⟩ := (o.v537254 s f (by rw [Fintype.card_sum]; omega)
    ((o.w672774 k _ _ _).1 L₁ i (o.w496204 k ι ι _ _ G.w083164 (o.w783170 k ι _ c hc G.w083164)))).1
  exact ⟨N, a.trans (up _ (by omega)), w323364 (L := L₁) (L' := L₁) ▸ b⟩

end w872523
