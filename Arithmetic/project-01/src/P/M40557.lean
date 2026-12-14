import P.M48317
import P.M21059
import P.M31903
set_option autoImplicit false

namespace w249175.P.w540253
theorem v665726 : w159674 fun {_ _ A _ _} _ => A.dim = 0 → ∀ a : w207321 A, a = 0 := fun K _ A m c s z a => by
  have : IsEmpty (Fin A.dim) := ⟨fun i => (Nat.not_lt_zero _ (i.2.trans_eq z)).elim⟩
  obtain ⟨w, h⟩ := s.emb.base.w069986 a
  rw [Subsingleton.elim w 0] at h
  exact s.emb.base.ker.2 a h
theorem gen {K : w186652} {A : w439130.w611278.w864268 K} {S : Set (v542217 A)} {P : v542217 A} (m : P ∈ S)
    (d : ∀ O : A.toOver.left.Opens, Nonempty O → ∃ R ∈ (AddSubgroup.zmultiples P : Set (v542217 A)), v251885 R O) : v129616 S :=
  ⟨1, one_ne_zero, fun O o => by
    obtain ⟨_, ⟨j, rfl⟩, w⟩ := d O o
    have k : P ∈ module S := AddSubgroup.subset_closure ⟨P, m, CategoryTheory.CategoryStruct.id _, inferInstance,
      (CategoryTheory.Category.comp_id _).symm⟩
    refine ⟨_, ?_, w⟩
    rw [one_nsmul]
    exact zsmul_mem k j⟩
theorem w938749 (hk : w678707) (w884758 : w214240) (mod : v824674) (w362200 : w355281) (can : w809085) (w670872 : w994896) (fin : w383877) (var : w361501) (w341858 : w677804) :
    w944105 fun {_ T _} _ _ _ k _ _ x _ => ∀ (h : ℕ) (a : T), {b : T | 2 • b = 0}.encard = (4 ^ h : ℕ) → a ≠ 0 → (∀ m : ℤ, w878349 k (x (m • a))) →
      (∀ p q, w929671 (fun m : ℤ => x (m • a)) (p * q) → w929671 (fun m : ℤ => x (m • a)) p ∨ w929671 (fun m : ℤ => x (m • a)) q) →
      ∃ g ≤ h, 1 ≤ (2 * Module.finrank ℚ k : ℝ) ^ ack 11 g * w626589 (ht ∘ x) a := by
  intro ι T D _ _ _ k R β x ξ τ M h a two a0 w628036 ir
  obtain ⟨L, G, eq, -⟩ := mod ι T D k R β x ξ τ M
  obtain ⟨Γ, hΓ⟩ := (w884758 ι T x L eq.w778835).1 (AddSubgroup.zmultiples a)
  have := Fintype.card_pos_iff.1 (two_pos.trans_le M.le.2.2)
  obtain ⟨m0, s1, s2, w624511⟩ := v121055 (fun e R h => (w135607.w791603 Q (Equiv.refl ι) h).imp fun _ o => o.2) M.cut (w670872 ι T D k R β x ξ τ M) w628036 ir hΓ
  have := M.fd
  have : NumberField k := ⟨⟩
  obtain ⟨A, c, θ, σ, v1, v2, v3⟩ := var k ι Γ (fun b => x b) L ⟨fun a => eq.w778835.ne a, fun a b => eq.w778835.add a b⟩ eq.w824653
    (fun a b o => Subtype.ext (M.inj _ _ o)) s1 s2 w624511
  obtain ⟨P, hP⟩ := v2 ⟨a, m0⟩ (by simpa only [one_smul] using w628036 1)
  obtain ⟨s⟩ := w362200 k A _ c
  have z : A.dim ≠ 0 := fun o => a0 (congrArg Subtype.val (hP.symm.trans ((congrArg θ (v665726 k A _ c s o _)).trans (map_zero θ))))
  have e : c.v599583 P = w626589 (ht ∘ x) a := by
    have w : ∀ j : ℕ, (ht ∘ s.y) (j • up A P) = (ht ∘ x) (j • a) := fun j => (w711638 hk σ (v1 _ s.emb.w074208 _)).trans (by
      rw [map_nsmul, hP]
      rfl)
    rw [(can k A _ c s).2]
    unfold w626589
    simp only [w]
  refine ⟨A.dim, ?_, ?_⟩
  · obtain ⟨H, ϑ, t1, -, t2, w823203, w748634, w874698⟩ := s.emb.w456816
    have o := Set.encard_le_encard_of_injOn (f := fun b : w207321 A => (θ b).1) (s := {b | 2 • b = 0}) (t := {b | 2 • b = 0})
      (fun b o => congrArg Subtype.val ((map_nsmul θ 2 b).symm.trans ((congrArg θ o).trans (map_zero θ))))
      (Subtype.val_injective.comp θ.injective).injOn
    rw [two, (fin _ _ _ _ _ _ H ϑ _ ⟨s.emb.base, t1, t2, w823203, w748634, w874698⟩).2] at o
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).1 (Nat.cast_le.1 o)
  · refine (w341858 k A _ c s z _ (gen (P := P) e.le (v3 _ fun b n q w => hΓ.le b.2 n q ?_))).1
    rintro _ ⟨j, rfl⟩
    exact w (j • ⟨a, m0⟩) ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, by rw [← hP, ← map_zsmul, ← map_zsmul]⟩
end w249175.P.w540253

open w249175.P.w540253 in
theorem w249175.P.w712315 (hk : w249175.w678707) (ql : w249175.v675595) (w884758 : w249175.w214240) (mod : w249175.v824674) (w715738 : w249175.w188430) (w074208 : w249175.w974965) (w362200 : w249175.w355281) (w648953 : w249175.w878822)
    (ind : w249175.w226838) (w763651 : w249175.w937554) (can : w249175.w809085) (rat : w249175.w275580) (w670872 : w249175.w994896) (w083820 : w249175.w233236) (fin : w249175.w383877) (var : w249175.w361501) (w341858 : w249175.w677804)
    (tor : w249175.w804198) (w312328 : w249175.w052703) (w799927 : w249175.w533007) : w249175.w478219 := by
  intro cg K _ A m c
  obtain ⟨s⟩ := w362200 K A m c
  have inj := (w074208 K A m c).2.1
  have d0 := Module.finrank_pos (R := ℚ) (M := K)
  rcases eq_or_ne A.dim 0 with z | z
  · exact (Set.encard_le_one_iff.2 fun a b _ _ => inj ((v665726 K A m c s z _).trans (v665726 K A m c s z _).symm)).trans
      (Nat.one_le_cast.2 (pow_pos (mul_pos two_pos d0) _))
  obtain ⟨-, T, _, x, τ, ρ, p⟩ := w715738 _ s.e s.W s.κ s.ε s.θ s.w457948
  obtain ⟨ψ, h1, -, h3, -⟩ := w648953 K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ p
  obtain ⟨f1, -, -, w816711, -⟩ := hF _ (h1 4).1
  have r := rat K A m c s T x τ ρ p _ (h1 4).1 _ 1 f1 (h1 4).2
  have M := w763651 K A m c s T x τ ρ p z
  obtain ⟨Λ, u, H, ϑ, w992810, -⟩ := w083820 _ s.e s.W s.κ s.ε s.θ s.w457948 T x τ ρ p
  obtain ⟨w379032, two⟩ := fin _ _ T _ Λ u H ϑ x w992810
  obtain ⟨w747348, w583709, -⟩ := (w799927 A.dim).1 (Nat.pos_of_ne_zero z)
  have n := v551004 d0 s.fd.2 (ack_le_ack (by decide : 7 ≤ 8) le_rfl) w747348 (ack_le_ack (by decide : 10 ≤ 13) le_rfl)
  refine ((Set.encard_le_encard_of_injOn (f := fun P => F (ψ 4) (w249175.up A P)) (fun P hP => ?_) ((w816711 h3).comp inj).injOn).trans
    (tor cg _ T _ s.k _ _ x _ τ M (w379032 _ (w531508 _)))).trans (Nat.cast_le.2 n)
  refine ⟨(r P).1, by_contra fun w408590 => ?_⟩
  obtain ⟨n, n0, hn, ir⟩ := w312328 cg K A m c s T x τ ρ p z _ (h1 4).1 _ 1 f1 (h1 4).2 P
  obtain ⟨g, le, o⟩ := w938749 hk w884758 mod w362200 can w670872 fin var w341858 _ T _ s.k _ _ x _ τ M _ _ two
    (fun o => w408590 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0, o⟩)) (fun j => by
      have o := (r (j • n • P)).1
      rwa [map_zsmul, map_nsmul, map_zsmul, map_nsmul] at o) ir
  have q := (can K A m c s).1.2
  have e : c.v599583 (n • P) = ((n : ℤ) : ℝ) ^ 2 * c.v599583 P := by
    rw [← natCast_zsmul]
    exact (ql _ _ q).1 n P
  have w := (r (n • P)).2
  rw [e, map_nsmul, map_nsmul] at w
  exact w570428 d0 s.fd.2 (ack_le_ack le_rfl le) (ack_pos _ _) w583709 hn o w hP (q.1 P)
