import Mathlib
import R.M92452
import R.M30114
import R.M61719
import R.M98547
import R.M40628
import R.M19847
import R.M95276
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

private theorem w618865 {A : Scheme.{u}} (I : A.IdealSheafData) :
    (∃ x, x ∈ I.support) ↔ I ≠ ⊤ := by
  constructor
  · rintro ⟨x, hx⟩ rfl
    rw [Scheme.IdealSheafData.support_top] at hx
    exact hx
  · intro w713276
    by_contra hc
    push Not at hc
    exact w713276 ((Scheme.IdealSheafData.support_eq_bot_iff I).mp
      (SetLike.ext fun x => iff_of_false (hc x) (fun hmem => hmem)))

private theorem w612111 {A B : Scheme.{u}} (e : A ≅ B) (J : B.IdealSheafData) :
    J.comap e.hom = ⊤ ↔ J = ⊤ := by
  constructor
  · intro w513829
    have h1 : (J.comap e.hom).comap e.inv = J := by
      rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]
    rw [← h1, w513829]
    simp
  · rintro rfl
    simp

namespace w129261

variable {X : Scheme.{u}}

theorem w473641 (s : w129261 X) (j : ℕ) :
    s.w284677.w011900 j = s.w011900 (s.w728054 j) := by
  have h0 : s.w284677.isoZero.hom = s.w011900 (s.w728054 0) := s.w147530
  rw [w521459, w511506, h0]
  exact s.w258410 (s.w568717 (Nat.zero_le j))

theorem w280504 (s : w129261 X) {i : ℕ} (hi : i < s.length)
    (h : s.center i ≠ ⊤) :
    ∃ j, j < s.w935166 ∧ s.w728054 j = i := by
  have hex : ∃ n, i < s.w728054 n :=
    ⟨s.w935166, by rw [s.w273661]; exact hi⟩
  obtain ⟨n, hn1, hn2, hn3⟩ :
      ∃ n, i < s.w728054 n ∧ (∀ m, m < n → ¬ (i < s.w728054 m)) ∧ n ≤ s.w935166 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm,
      Nat.find_le (by rw [s.w273661]; exact hi)⟩
  cases n with
  | zero => exact absurd (s.w321472 hn1) h
  | succ m =>
      have hmi : s.w728054 m ≤ i := not_lt.mp (hn2 m (Nat.lt_succ_self m))
      refine ⟨m, by omega, ?_⟩
      rcases eq_or_lt_of_le hmi with heq | hlt
      · exact heq
      · exact absurd (s.w443915 hlt hn1) h

end w129261

namespace w095652

theorem w460277 {X' X : Scheme.{u}} {φ : X' ⟶ X}
    {t : w129261 X'} {s : w129261 X}
    (h : w095652 φ t s) :
    w543961 φ t.w284677 s := by
  obtain ⟨hlen, σ, w579418, w424931, w362383⟩ := h
  have w853295 : ∀ (i : ℕ) (hi : i ≤ t.length),
      IsPullback (σ i hi) (t.w011900 i) (s.w011900 i) φ :=
    w232367 φ t s t.length σ w579418 w424931
  have w209607 : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ t.length),
      IsPullback (σ b hb) (t.v105279 hab) (s.v105279 hab) (σ a (hab.trans hb)) :=
    w677716 t s t.length σ w424931
  obtain ⟨e, he1, w441559⟩ :
      ∃ e : ∀ i : ℕ, i ≤ t.w284677.length →
          (t.w284677.v482225 i ≅ Limits.pullback φ (s.w011900 (t.w728054 i))),
        (∀ (i : ℕ) (hi : i ≤ t.w284677.length),
            (e i hi).hom ≫ Limits.pullback.fst φ (s.w011900 (t.w728054 i))
              = t.w011900 (t.w728054 i)) ∧
        (∀ (i : ℕ) (hi : i ≤ t.w284677.length),
            (e i hi).hom ≫ Limits.pullback.snd φ (s.w011900 (t.w728054 i))
              = σ (t.w728054 i)
                  (t.w048164 (show i ≤ t.w935166 from hi))) := by
    refine ⟨fun i hi => ((w853295 (t.w728054 i)
        (t.w048164 (show i ≤ t.w935166 from hi))).flip).isoPullback, ?_, ?_⟩
    · intro i hi
      exact ((w853295 (t.w728054 i)
        (t.w048164 (show i ≤ t.w935166 from hi))).flip).isoPullback_hom_fst
    · intro i hi
      exact ((w853295 (t.w728054 i)
        (t.w048164 (show i ≤ t.w935166 from hi))).flip).isoPullback_hom_snd
  refine ⟨t.w728054, e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h1 := t.w530093 hi
    omega
  · intro i j _ hij
    exact t.w318040 hij
  · exact t.w273661.trans hlen
  · intro i hi
    have hi' : i < t.length := by omega
    have hcomap : ((s.center i).comap (Limits.pullback.snd φ (s.w011900 i))).comap
        (((w853295 i hi'.le).flip).isoPullback.hom) = t.center i := by
      rw [← Scheme.IdealSheafData.comap_comp,
        ((w853295 i hi'.le).flip).isoPullback_hom_snd]
      exact (w362383 i hi').symm
    rw [w618865]
    constructor
    · intro w713276
      refine t.w280504 hi' ?_
      intro htop
      exact w713276 ((w612111 _ _).mp (hcomap.trans htop))
    · rintro ⟨j, hj, rfl⟩
      intro htop
      refine t.w060257 hj ?_
      rw [← hcomap, htop]
      simp
  · intro i hi
    rw [he1 i hi, t.w473641]
  · intro i hi hr
    have w521748 : t.w728054 (i + 1) ≤ t.length :=
      t.w048164 (show i + 1 ≤ t.w935166 from hi)
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc, he1, s.v705613, he1, t.w402886 i]
      exact t.w258410 (t.w568717 (Nat.le_succ i))
    · rw [Category.assoc, Category.assoc, w441559, s.v605790, ← Category.assoc, w441559,
        t.w402886 i]
      exact (w209607 (t.w728054 i) (t.w728054 (i + 1))
        (t.w568717 (Nat.le_succ i)) w521748).w.symm
  · intro i hi
    rw [w441559 i hi.le]
    exact w362383 (t.w728054 i) (t.w530093 hi)

end w095652

end w947660
