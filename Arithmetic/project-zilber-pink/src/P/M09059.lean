import P.M97992
import P.M90647

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w167885
open Matrix MvPolynomial NumberField w581521.w933418 w128585
open w704916 (v463352)
open Subring (inclusion)
theorem w443551 {σ B : Type} [CommRing B] {ρ : σ → B} {a : B} {R R'} (h : w399838.C.w901829 R ρ a) (l : R ≤ R') : w399838.C.w901829 R' ρ a :=
  h.imp fun _ p => ⟨⟨p.1.1.trans l, fun m => (p.1.2 m).trans (Int.ofNat_le.2 l)⟩, p.2⟩
theorem w500367 {D : w063846} {C : D.v410370} {s K N R R'} {a : w132440 C s K N} (h : w399838.C.w294455 R a) (l : R ≤ R') : w399838.C.w294455 R' a :=
  let ⟨n, υ, ζ, p, q, u, v, w⟩ := h
  ⟨n, υ, ζ, ⟨p.1.trans l, p.2.1, w399838.K.P.w377051 p.2.2 l⟩, ⟨w399838.w060607.w758391 q.1 l, q.2⟩, w443551 u l, fun i => w443551 (v i) l,
    fun b => ⟨(w b).1, fun i => w443551 ((w b).2.1 i) l, fun i => w443551 ((w b).2.2 i) l⟩⟩
theorem w338591 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (c1 : v739701) (c2 : w171972) (w915672 : w534748) (w905775 : w790561) (w383179 : w998768) (w550517 : w930921) (w548892 : w570065) (w421463 : w182288)
    (w858088 : w600746) (inj : v169275.w256031) (w733344 : w399838.C.w236255) (w511031 : w399838.M.w857780 (fun R => ℱ (ℱ R)) S) : w399838.M.w328428 (w399838.w733626 ℱ) S := fun D 𝔱 T o m x R w007793 z₀ xs ε li => by
  obtain ⟨s, l, H, μ, N₀, K, W, sh, sz, h1, h2, A, g, w265582, h⟩ := w511031 D 𝔱 T o m x R w007793 z₀ xs ε li
  obtain ⟨𝒢, ok, G, pr⟩ := w733344 _ _ _ _ W _ H _ A _ sz.2.2.2 g
  refine ⟨s, l, H, μ, N₀, K, 𝒢, sh, ⟨w399838.M.w587893 sz.1 (w983202.w382937 2), sz.2.1.trans (w983202.w382937 2), sz.2.2.1.trans (w399838.M.w838905 (w983202.w382937 2)),
    fun a k => w500367 (pr a k) (w983202.w382937 2)⟩, A.fin.2.2.1, h1, h2, G, fun p hp n v r m₀ δ w991681 => ⟨W.v117384 v, ?_⟩⟩
  have h := h p hp.out n v r m₀ δ w991681
  obtain ⟨a1, a2, a3, w560602, w531508, w142267, a7⟩ := c1 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨w747348, w583709, w462446, w810668⟩ := c2 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨d1, d2, d3, w485701, w531433⟩ := w915672 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨e1, e2, w694113⟩ := w905775 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨f1, f2⟩ := w858088 _ _ _ _ W _ H _ A p v h T o m _ _ _ _ w265582 ε.symm.surjective w991681.w883369.dense.1 fun y I τ c i =>
    ((inj T m _ p w991681.w072863.w113447 y).2 I τ c ⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩).1
  exact { w373349 := f1, exp := f2, all := a1, dom := a2, w499190 := a3, w620617 := w560602, w857745 := w531508, sg := w142267, w105194 := a7, loc := w747348, w700060 := w583709, w156588 := w462446, eta := w810668
          cover := d1, fin := d2, w548916 := d3, up := w485701, meet := w531433, w955998 := e1, w325576 := e2, w754461 := w694113
          fn := w383179 _ _ _ _ W _ H _ A p v h 𝒢 ok, tg := w550517 _ _ _ _ W _ H _ A p v h 𝒢 ok
          w561042 := w548892 _ _ _ _ W _ H _ A p v h _ _ _ _ w991681.w883369.w499190, w800795 := w421463 _ _ _ _ W _ H _ A p v h T o m _ w265582 }
end w581521.w167885
namespace w581521.w464112
open Matrix w581521.w397618 w581521.w933418 w581521.w243304
theorem w783330 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (w072722 : w909851) (w622782 : w399838.M.w415626 ℱ S) (w774495 : w399838.M.w363655 ℱ S) (sp : w399838.M.w053719 ℱ S) (w145165 : w399838.M.w824036 ℱ S) (w002935 : w399838.M.w328428 ℱ S) (phi : w399838.M.w364640 ℱ S) :
    w399838.M.v824674 (w399838.w733626 ℱ) S fun b 𝒢 => ∀ g ∈ 𝒢, w399838.C.w294455 b g := fun D c 𝔱 m₀ R w007793 h₀ _ => by
  have := w983202.v157470 w007793.1.1
  obtain ⟨T, o, m, z₀, wt, ε, a, ha⟩ := w622782 D 3 R w007793.1 w399838.M.w043570
  obtain ⟨x, rfl, xs⟩ := (w774495 D _ 3 T o m _ z₀).1 c (w072722 D c 𝔱 w007793.2.1).1 (w399838.M.w763140 w007793.2.2.1)
  obtain ⟨r, _, r1, r2, h1⟩ := sp D 𝔱 T o m x _ w007793.up z₀.up xs m₀ h₀ (by omega)
  have h3 := w145165 D _ 𝔱 3 T o m _ w007793.up z₀ rfl
  obtain ⟨s, l, H, μ, N₀, K, 𝒢, sh, ⟨s1, _, w624511, w886459⟩, w560602, w531508, w142267, a7, h2⟩ := w002935 D 𝔱 T o m x (ℱ (ℱ (ℱ (ℱ R)))) w007793.up z₀.up xs.up ε ⟨wt, a, ha⟩
  have h4 := phi D 𝔱 T o m x _ w007793.up z₀.up xs.up ε ⟨wt, a, ha⟩ s l H μ N₀ K 𝒢 sh s1
  have := w983202.mul R (a := 3) (c := m₀)
  replace w531508 := (Nat.dvd_factorial (by have := r1.pos; positivity) (w983202.mul (ℱ (ℱ (ℱ R))) (a := 3 * m₀) (c := r))).trans w531508
  refine ⟨s, l, H, μ, r, N₀, K, 𝒢, sh, w399838.M.w587893 s1, r1, r2, w560602, w531508, by omega, w624511.trans w399838.M.w838905, fun g k => w167885.w500367 (w886459 g k) (by omega), a7,
    fun p hp _ v => ?_⟩
  have n : (True ∧ (ℱ (ℱ R)) < p) ∧ ¬ p ∣ N₀ ∧ (ℱ (ℱ (ℱ (ℱ (ℱ (ℱ R)))))) < p := ⟨⟨trivial, by omega⟩, Nat.not_dvd_of_pos_of_lt w560602 (by omega), by omega⟩
  replace h1 := w399838.M.w815837 h1 hp.out v
  refine ⟨h1.1, fun k => ?_⟩
  obtain ⟨δ, s2, w731930⟩ := h1.2 fun a ha => k a (w142267 (w399838.M.w838905 (by omega) ha))
  refine ⟨_, s2, fun w729349 => ?_⟩
  obtain ⟨j, A, e⟩ := s2.w698839.2.2.1
  have g : w319430 (S.C D) 𝔱 o m x v K r m₀ δ := ⟨k, w729349, ⟨(hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 ((d.mul_left _).trans w531508)).symm,
    (hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 (((d.mul_left 3).mul_right _).trans w531508)).symm⟩, s2, w731930,
    h3 p hp.out n.1.2 v.V v.lt v.lt (fun a ha => k a (w142267 (w399838.M.w838905 (by omega) ha))) δ ⟨s2.w698839.1, s2.w698839.2.1,
      ⟨j, of fun i i' => m₀ * A i i', e.trans (by ext; simp [mul_assoc])⟩, s2.w698839.2.2.2⟩⟩
  obtain ⟨𝒜, F⟩ := h2 p n.2.1 v r m₀ δ g
  obtain ⟨Φ, G⟩ := h4 p n.2.2 v r m₀ δ g 𝒜 F
  exact ⟨𝒜, Φ, w260626 F G⟩
end w581521.w464112
