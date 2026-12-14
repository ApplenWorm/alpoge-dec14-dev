import Mathlib.Data.Matrix.ColumnRowPartitioned
import P.M24645
import P.M51165
import P.M08743
import P.M20545
import P.M71523

section

section
open w403962.v227629 w403962.w730781
namespace w403962.w864268.w552837

open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {e : w456366 →+* ℂ}
  {ι : Type} [Fintype ι] {Λ : AddSubgroup E} {f : E → ι → ℂ} {K : w982096}

theorem w779599 (h : w208862 e Λ f) {g : RingAut w456366}
    {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g x))
    (h₁ : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ w, w346392 f σ z w)
    (h₂ : ∀ w w' (n : ℕ), n ≠ 0 → n • w ∈ Λ → n • w' ∈ Λ →
      ∃ z z', w346392 f σ z w ∧ w346392 f σ z' w' ∧
        w346392 f σ (z + z') (w + w')) :
    ∃ φ : E ⧸ Λ →+ E ⧸ Λ, w242698 f σ φ := by
  have ex : ∀ z, ∃ w, w346392 f σ z w :=
    fun z => h.w867883 (fun n =>
    w759781 h (σ := σ) (z := z) (c := 0)
    (y := 0) (n.trans (zero_smul _ _).symm) rfl) fun p d hp k => by
      have w391106 : ∀ y : ι → ℂ, eval₂ e (fun s => σ (y s)) p =
          σ (eval₂ (e.comp g.symm.toRingHom) y p) := fun y => by
        refine Eq.trans ?_ (eval₂_comp_left σ.toRingHom _ y p).symm
        congr 1
        exact RingHom.ext fun x => ((hσ _).trans (congrArg e (g.apply_symm_apply x))).symm
      have := Continuous.ext_on h.w064780 (w822451
        (e.comp g.symm.toRingHom) (g := f)
        (fun s => (continuous_apply s).comp h.diff.continuous) p) (continuous_const (y := 0)) (by
          rintro z ⟨n, n0, hn⟩
          obtain ⟨w, c, hc⟩ := h₁ z n n0 hn
          refine σ.injective ?_
          rw [← w391106, hc, w756502 e hp, k, mul_zero, map_zero])
      rw [w391106, congrFun this z, map_zero]
  have two : ∀ {z w : Fin 2 → E}, w346392 f σ (z 0) (w 0) →
    w346392 f σ (z 1) (w 1) →
      w346392 (fun (z : Fin 2 → E) (x : Fin 2 → ι) => ∏ j, f (z j) (x j)) σ z w := by
    rintro z w ⟨c, a⟩ ⟨c', b⟩
    refine ⟨c * c', funext fun x => ?_⟩
    simp only [Fin.prod_univ_two, map_mul, congrFun a, congrFun b, Pi.smul_apply, smul_eq_mul]
    ring
  refine w529396 h ex (fun z w z' w' a b => ?_) fun _ _ => id
  obtain ⟨v, w573381⟩ := ex (z + z')
  let T : (Fin 2 → E) →L[ℂ] Fin 2 → E := .pi ![.proj 0 + .proj 1, .proj 1]
  have k := w384422 (h.pow 2) (T := T) (fun z m => Fin.forall_fin_two.2
    ⟨fun _ => Λ.add_mem (m 0 trivial) (m 1 trivial), fun _ => m 1 trivial⟩) hσ (fun w n n0 m => by
      obtain ⟨z, z', a, b, c⟩ := h₂ (w 0) (w 1) n n0 (m 0 trivial) (m 1 trivial)
      exact ⟨![z, z'], two a b, two c b⟩) (two (z := ![z, z']) (w := ![w, w']) a b)
  exact (w746765 h w573381).2
    ((w746765 (h.pow 2) (two (z := T ![z, z']) (w := ![v, w']) w573381 b)).1 k 0
      trivial)

theorem w841853 (h : w208862 e Λ f) {Q : Type} [AddCommGroup Q]
    {L : AddSubgroup Q} (r : Q →+ E)
    (ker : ∀ a, r a ∈ Λ ↔ a ∈ L) (w069986 : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ a, r a = z)
    (den : ∀ a, ∃ n : ℕ, n ≠ 0 ∧ n • a ∈ L) (Φ : w558530 K →* AddMonoid.End (Q ⧸ L))
    (co : ∀ (g : w558530 K) (σ : RingAut ℂ), (∀ x, σ (e x) = e (g.1 x)) → ∀ a a' : Q, Φ g a = a' →
      w346392 f σ (r a) (r a')) :
    ∃ (A : w667230 K) (c u : _) (π : Q ⧸ L →+ w316265 A), w617321 e A c Λ f u ∧
      (∀ a : Q, w765524.w560990 A e rfl (π a) = u (r a)) ∧ Function.Injective π ∧
      (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧ ∀ g y, π (Φ g y) = g • π y := by
  obtain ⟨A, c, u, k⟩ := h.w701717 K fun σ s => by
    obtain ⟨g₀, h₀⟩ := w001430 e (σ.toRingHom.comp e)
    obtain ⟨g, hg⟩ : ∃ g : w558530 K, ∀ x, σ (e x) = e (g.1 x) :=
      ⟨⟨g₀, fun x hx => e.injective ((h₀ x).trans (s x hx))⟩, fun x => (h₀ x).symm⟩
    refine w779599 h hg (fun z n n0 m => ?_) fun w w' n n0 m m' => ?_
    · obtain ⟨a, rfl⟩ := w069986 z n n0 m
      obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
      exact ⟨_, co g σ hg a a' q.symm⟩
    · have : ∀ a' : Q, ∃ a : Q, Φ g a = a' := fun a' => by
        obtain ⟨a, q⟩ := QuotientAddGroup.mk_surjective (Φ g⁻¹ a')
        refine ⟨a, ?_⟩
        rw [q]
        change (Φ g * Φ g⁻¹) _ = _
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      obtain ⟨a', rfl⟩ := w069986 w n n0 m
      obtain ⟨b', rfl⟩ := w069986 w' n n0 m'
      obtain ⟨a, p⟩ := this a'
      obtain ⟨b, q⟩ := this b'
      refine ⟨_, _, co g σ hg a a' p, co g σ hg b b' q, ?_⟩
      rw [← map_add, ← map_add]
      exact co g σ hg _ _ ((map_add (Φ g) _ _).trans (congrArg₂ (· + ·) p q))
  have u0 : ∀ a, u (r a) = 0 ↔ a ∈ L := fun a => by rw [← ker, ← k.ker, AddMonoidHom.mem_ker]
  choose j hj using fun a : Q => (k.w875561 (r a)).2 (by
    obtain ⟨n, n0, m⟩ := den a
    exact h.alg _ n n0 (map_nsmul r n a ▸ (ker _).2 m))
  let j' : Q →+ w316265 A := .mk' j fun a b => w446669 A e (by
    beta_reduce
    rw [map_add, hj, hj, hj, map_add, map_add])
  have w271445 : ∀ a, j' a = 0 ↔ a ∈ L := fun a => by
    rw [← u0, ← hj, ← (w446669 A e).eq_iff, map_zero]
    rfl
  refine ⟨A, c, u, QuotientAddGroup.lift L j' fun a m => (w271445 a).2 m, k, hj,
    (injective_iff_map_eq_zero _).2 fun y q => ?_, fun P t => ?_, fun g y =>
      w446669 A e ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact (QuotientAddGroup.eq_zero_iff a).2 ((w271445 a).1 q)
  · obtain ⟨n, n0, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 t
    obtain ⟨z, q⟩ := k.surj (w765524.w560990 A e rfl P)
    obtain ⟨a, rfl⟩ := w069986 z n n0.ne' (by
      rw [← k.ker, AddMonoidHom.mem_ker, map_nsmul, q, ← map_nsmul, hn, map_zero])
    exact ⟨a, w446669 A e ((hj a).trans q)⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
    obtain ⟨σ, s⟩ := w799205 e g.1
    rw [← q]
    exact (hj a').trans ((k.w489535 s (hj a) _).2 (co g σ s a a' q.symm)).symm

end w403962.w864268.w552837

end

section
open w403962.w393261 w403962.v227629 w403962.w730781 w403962.w732699
namespace w403962.w864268.w552837

open Matrix
variable {g : ℕ} {e : w456366 →+* ℂ} {ε : ℚ → w456366} {L : w982096}
    {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : w882018 (Fin g) → w456366} {Φ : w418408.w534415 L (Fin g)}

noncomputable def w322484 (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  (AddMonoidHom.mk' (fun l => w635763 Ω (w099752 l)) fun l l' => by
    rw [w340534, w489543]).range

theorem w317088 (h : w246677 e Ω c ε θ) (a : w882018 (Fin g))
    (b : v892385 (Fin g) 4) :
    w456002 4 Ω (w940000 a) b = c * e (w880829 4 ε θ a b) := by
  rw [← w382175, w880829, w880829, map_mul, h.ex, h.w456816, mul_left_comm]

theorem w167776 (h : w246677 e Ω c ε θ)
    (a : w882018 (Fin g)) : ∃ t : ℂ, t ≠ 0 ∧
    w638621 4 Ω (w635763 Ω (w940000 a)) = t • fun b =>
      e (w880829 4 ε θ a b) := by
  have k := h.sg.w332979 4 (w940000 a)
  refine ⟨_, mul_ne_zero (inv_ne_zero (w232323 _)) fun z : c = 0 =>
    h.sg.w023966 (m := 4) (by decide)
    four_ne_zero (w940000 a) (funext fun b => by
      rw [w317088 h, z, zero_mul, Pi.zero_apply]),
    ((eq_inv_smul_iff₀ (w232323 _)).2 k.symm).trans (Eq.trans (congrArg _ ?_)
      (mul_smul _ _ _).symm)⟩
  exact funext (w317088 h a)

theorem w009642 (h : w021954 Ω) (z : Fin g →
    ℂ) (n : ℕ) (n0 : n ≠ 0) (m : n • z ∈ w322484 Ω) :
    ∃ a, w635763 Ω (w940000 a) = z := by
  obtain ⟨P, hP⟩ := h.w643088
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨l, hl⟩ := m
  obtain ⟨a, rfl⟩ := w877994 (x := a) ⟨n, l, n0, P.injective (by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← hl, hP]
    rfl)⟩
  exact ⟨a, by rw [hP]⟩

theorem w830156 (h : w246677 e Ω c ε θ) :
    w208862 e (w322484 Ω) (w638621 4 Ω) := by
  obtain ⟨P, hP⟩ := h.sg.w643088
  obtain ⟨Λ, m, k⟩ := w987837 h.sg
  obtain rfl : Λ = w322484 Ω := AddSubgroup.ext fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, m]
    constructor
    · intro t
      rw [← hP]
      refine (AddSubgroup.closure_le ((w322484 Ω).comap (P : w340506 (Fin g) →+ _))).2 ?_ t
      rintro _ ⟨l, rfl⟩
      exact ⟨l, (congrFun hP _).symm⟩
    · rintro ⟨l, t⟩
      exact AddSubgroup.subset_closure ⟨l, P.injective (hP ▸ t)⟩
  refine ⟨k.diff, k.ne, k.inj, k.w729444, k.w115587, fun z n n0 m => ?_⟩
  obtain ⟨a, rfl⟩ := w009642 h.sg z n n0 m
  obtain ⟨t, -, ht⟩ := w167776 h a
  exact ⟨t, _, ht⟩

theorem w047423 (h : w246677 e Ω c ε θ)
    (co : w418408.w978993 ε θ Φ) :
    ∃ (A : w667230 L) (d u : _) (π : w882018 (Fin g) ⧸ w429632
      (Fin g) →+ w316265 A),
      w617321 e A d (w322484 Ω) (w638621 4 Ω) u ∧
        (∀ a : w882018 (Fin g),
        w765524.w560990 A e rfl (π a) = u (w635763 Ω (w940000 a))) ∧
      Function.Injective π ∧ (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧
      ∀ τ y, π (Φ τ y) = τ • π y := by
  obtain ⟨P, hP⟩ := h.sg.w643088
  refine w841853 (w830156 h) (.mk' (fun a =>
    w635763 Ω (w940000 a)) fun a b => by
    rw [← w489543]
    refine congrArg (w635763 Ω) ?_
    ext <;> simp [w940000]) (fun a =>
      ?_) (w009642 h.sg) w123647 Φ fun τ σ s
        a a' q => ?_
  · refine (exists_congr fun l => ?_).trans w145018.symm
    change w635763 Ω _ = w635763 Ω _ ↔ _
    rw [← hP, P.injective.eq_iff, eq_comm]
  · obtain ⟨x, -, hx⟩ := co τ a a' q
    obtain ⟨t, -, ht⟩ := w167776 h a
    obtain ⟨t', t0, ht'⟩ := w167776 h a'
    refine ⟨σ t * e x / t', funext fun b => ?_⟩
    change σ (w638621 4 Ω (w635763 Ω (w940000 a)) b) = _ *
      w638621 4 Ω (w635763 Ω (w940000 a')) b
    simp only [ht, ht', Pi.smul_apply, smul_eq_mul, map_mul, s, congrFun hx b]
    field_simp

end w403962.w864268.w552837

end

end

section

section
open w403962.w393261 w403962.v227629 w403962.w732699
open Matrix Module
noncomputable section
namespace w403962.w864268.w552837

variable {K M L : w982096} [NumberField K] [NumberField M] [NumberField L] {A : w667230 K}
    {e : w456366 →+* ℂ}
  {ε : ℚ → w456366} {g l : ℕ} {X : w366926 M e ε (Fin g)}
    {π : w882018 (Fin g) →+ w316265 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → w882018 n →ₗ[ℚ] w882018 (Fin g)}

open CategoryTheory AlgebraicGeometry in
theorem w244067 {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : w340506 (Fin g) →+ w967473 A e} (t : w567798 A Ω j)
    (hε : ∀ t, e (ε t) = w244397 t) :
      ∃ (M : w982096) (_ : NumberField M) (X : w366926 M e ε (Fin g)) (π : _),
      w054684 A X π ∧ X.Ω = Ω ∧ ∀ a,
        w765524.w560990 A e rfl (π a) = j (w940000 a) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := w765524.w560990 A (i := algebraMap K w456366) e rfl
  have inj : Function.Injective io := w973172 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : w967473 A e} (q : n • y = 0) : ∃ P, io P = y :=
    w653375
      (w358375 w600479) rfl z q
  have tor : ∀ {n} {a : w882018 (Fin g)}, n • a ∈ w429632 _ →
    (m * n) • j (w940000 a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (w273587.2 ha)
  choose π₀ hπ using fun a : w882018 (Fin g) => show ∃ y, io y = j (v387152 g a) by
    obtain ⟨n, n0, hn⟩ := w123647 a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : w882018 (Fin g) →+ w316265 A :=
    AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (w940000 a) := hπ
  have fx (σ : w581640 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : w581640 (e '' K) →* Module.End ℤ (w967473 A e) :=
    { toFun σ := (w615280 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => w765524.ext (by
        change w894328 (RingHom.id ℂ) ≫ P.v036027 = _
        simp [w894328])
      map_mul' σ τ := LinearMap.ext fun P => w765524.ext (by
        change w894328 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.v036027 =
          w894328 (σ.1 : ℂ →+* ℂ) ≫ w894328 (τ.1 : ℂ →+* ℂ) ≫ P.v036027
        simp [w894328]) }
  have w733344 (σ : w581640 (e '' K)) (ν : w558530 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := w765524.ext (by
    change w894328 (σ.1 : ℂ →+* ℂ) ≫ w894328 e ≫ _ =
      w894328 e ≫ w894328 (ν.1 : w456366 →+* w456366) ≫ _
    rw [← Category.assoc, ← Category.assoc, w261056, w261056]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, w457948, lc, hΦ⟩ :=
    v935882.w433223.w564606 (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := w865296 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := w220579 e (fx σ)
      rw [w733344 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.w000105 (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((w457948.ex r).trans (hε r).symm)
  have w670872 (γ : w558530 M) (σ : w558530 K) (q : σ.1 = γ.1) (a a' : w882018 (Fin g))
    (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := w475140 e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, w733344 _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := Affine.w911322 K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, v935882.w451752 w457948 c0 lc
    ⟨max m' (max m 2), ?_⟩, w457948⟩, π, ⟨le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, w670872, j, t, hπ⟩, rfl, hπ⟩
  · rintro γ ⟨l, _, ι, l1, w079641⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine w670872 γ (v243971 le γ) rfl a a (w765524.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ w079641 (π a).w361092 ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg w765524.w361092 (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact w377045.1
      (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, w314287, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.surjective (io y)
    obtain ⟨a, rfl⟩ := w270022 w314287.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

theorem w156334 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : Fin g ⊕ Fin g → ℤ) :
    w635763 Ω (w099752 (a ∘ Sum.inl, a ∘ Sum.inr)) = fromCols Ω 1 *ᵥ fun j =>
      (a j : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, w635763]
  congr 2 <;> exact funext fun i => Complex.ofReal_intCast _

theorem w609087 {σ : K →+* ℂ} {U} {t : Fin g →
    _} {u : _ →+ w765524 A σ} {Ω N : Matrix (Fin g) (Fin g) ℂ}
    {m : ℕ} (d : w997497 A = g) (x : w420814 (U := U) t u) (s : w021954 Ω)
      (w314287 : N.det ≠ 0) (m0 : m ≠ 0)
    (k : ∀ z, u (N *ᵥ z) = 0 → ∃ a : _ ⊕ Fin g → ℤ, z = fromCols Ω 1 *ᵥ fun j => (a j : ℂ))
    (k' : ∀ a : _ ⊕ Fin g → ℤ, m • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (a j : ℂ)) = 0) :
    ∃ (e ε : _) (M : w982096) (_ : NumberField M) (X : w366926 M e ε (Fin g)) (π : _),
      w054684 A X π ∧ X.Ω = Ω ∧
      e.comp (algebraMap K w456366) = σ ∧ ∀ a ∈ w429632 _, π (m • a) = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e : w456366 →+* ℂ, e.comp (algebraMap K w456366) = σ := by
    have : Algebra.IsAlgebraic ℚ w456366 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K w456366 := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let _ := σ.toAlgebra
    exact ⟨(IsAlgClosed.lift : w456366 →ₐ[K] ℂ).toRingHom,
      RingHom.ext (IsAlgClosed.lift : w456366 →ₐ[K] ℂ).commutes⟩
  choose ε hε using fun t : ℚ => w019208 e (x := w244397 t)
    (let _ := e.toAlgebra; (w490886 t).tower_top w456366)
  obtain ⟨P, hP⟩ := s.w643088
  let j : w340506 (Fin g) →+ w967473 A e :=
    (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj : ∀ a, j a = u (N *ᵥ w635763 Ω a) := fun a => by rw [← hP]; rfl
  have k₂ : ∀ l ∈ w872015 g, j (m • l) = 0 := fun l hl => by
    obtain ⟨a, rfl⟩ := w467943.1 hl
    rw [map_nsmul, hj, ← k' (Sum.elim a.1 a.2), ← w156334]
    rfl
  obtain ⟨M, i, X, π, b, c, h⟩ := w244067 (j := j) ⟨d, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := k _ ((hj a).symm.trans z)
    rw [← w156334, ← hP] at q
    exact P.injective q ▸ AddSubgroup.subset_closure ⟨_, rfl⟩, m, m0, k₂⟩, U, t, u, N, x, w314287, hj⟩ hε
  refine ⟨e, ε, M, i, X, π, b, c, rfl, fun a z => w973172 A e rfl ?_⟩
  rw [map_zero, map_nsmul, map_nsmul, h, ← map_nsmul, k₂ _ (w377045.2 z)]

end w403962.w864268.w552837

end

end

section
open w403962.v227629 w403962.w732699
open Matrix Module
noncomputable section
namespace w403962.w864268.w552837

variable {K M : w982096} {A B C : w667230 K} {e : w456366 →+* ℂ} {ε : ℚ →
    w456366} {g : ℕ} {X : w366926 M e ε (Fin g)}
  {π : w882018 (Fin g) →+ w316265 A}

theorem w256460 [NumberField K] (Y : Finset w456366) :
    ∃ m, ∀ g : w558530 K, w027720 m g.1 → ∀ z ∈ Y, g.1 z = z := by
  have f := w312785 (N := (w581640 (Y : Set w456366)).comap
    (w558530 K).subtype) ⟨Y, fun _ a => a⟩
  let E₀ := fun w : w877358 K => (w152893 w).some
  refine ⟨f.toFinset.sup fun w => (E₀ w).p, fun g ⟨p, hp, e, lt, i⟩ => by_contra fun c => ?_⟩
  let E : w922753 (w877358.w980628 (e.comp (algebraMap K w456366))) :=
    ⟨p, e, fun _ => Iff.rfl⟩
  have a := Finset.le_sup (f := fun w => (E₀ w).p) (f.mem_toFinset.2 ⟨g, ⟨E, i⟩, c⟩)
  have b := ((E₀ _).w522751 _).1 ((E.w522751 p).2 dvd_rfl)
  rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq (E₀ _).prime.out hp.out] at b
  exact (b ▸ a).not_gt lt

theorem w054684.v016495 (h : w054684 A X π) (σ : w558530 K) (a) :
    ∃ a', σ • π a = π a' := by
  obtain ⟨n, n0, k⟩ := w467522 h a
  obtain ⟨a', e⟩ := h.w069986 (σ • π a) (isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨n, Nat.pos_of_ne_zero n0, by rw [← smul_comm, k, smul_zero]⟩)
  exact ⟨a', e.symm⟩

theorem w054684.w661249 (h : w054684 A X π) {j : ℕ}
    {P : w316265 A} (p : 2 ^ j • P = 0) : ∃ a, π a = P :=
  h.w069986 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, p⟩)

theorem w054684.w460716 [NumberField K] [NumberField M]
    (h : w054684 A X π) : ∃ m, ∀ σ : w558530 K, w027720 m σ.1 →
    ∀ (j : ℕ) (P : w316265 A), 2 ^ j • P = 0 → σ • P = P := by
  obtain ⟨S, hS⟩ := w777839 M
  obtain ⟨m₁, h₁⟩ := w256460 (K := K) S
  obtain ⟨m₂, h₂⟩ := X.w691979.w420516
  obtain ⟨n, n0, hn⟩ := h.ker.2
  obtain ⟨k, c, hc, d⟩ := w137061 (r := 2) n n0
  refine ⟨max m₁ m₂, fun σ i j P p => ?_⟩
  obtain ⟨a, rfl⟩ := h.w661249 p
  let D : w316265 A →+ w316265 A := DistribSMul.toAddMonoidHom _ σ - AddMonoidHom.id _
  have hD : ∀ P, D P = σ • P - P := fun _ => rfl
  rw [← sub_eq_zero, ← hD]
  refine w754597 π D hc d (w860462 (by
    positivity)) (fun j a p => ?_) j a p
  obtain ⟨a', e⟩ := h.v016495 σ a
  obtain ⟨γ, hγ⟩ : ∃ γ : w558530 M, σ.1 = γ.1 :=
    ⟨⟨σ.1, hS _ (h₁ σ (v227629.w992048 i (le_max_left ..)))⟩, rfl⟩
  have u := h.w670872 γ σ hγ a a' e
  rw [h₂ γ (hγ ▸ v227629.w992048 i (le_max_right ..)) j _ (by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact h.ker.1 ((map_nsmul π _ _).trans p))] at u
  rw [hD, e, ← map_sub, ← map_nsmul]
  exact hn _ (QuotientAddGroup.eq_iff_sub_mem.1 u.symm)

end w403962.w864268.w552837

end

end

section
open w403962.w393261 w403962.v227629 w403962.w732699
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace w403962.w864268.w552837

variable {K F M M' : w982096} {A : w667230 K} {B : w667230 F} {e : w456366 →+* ℂ} {ε : ℚ →
    w456366} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : w340506 (Fin g) →+ w967473 A e}
  {j' : w340506 (Fin g') →+ w967473 B e} {X : w366926 M e ε (Fin g)}
    {Y : w366926 M' e ε (Fin g')}
  {π : w882018 (Fin g) →+ w316265 A} {π' : w882018 (Fin g') →+ w316265 B}

theorem w799215 [NumberField K] (A : w667230 K) (hε : ∀ t,
    e (ε t) = w244397 t) (h : w997497 A = g) :
    ∃ (M : w982096) (_ : NumberField M) (X : w366926 M e ε (Fin g)) (π : _),
      w054684 A X π := by
  obtain ⟨Ω, j, t⟩ := w527136 A e h
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := w765524.w560990 A (i := algebraMap K w456366) e rfl
  have inj : Function.Injective io := w973172 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : w967473 A e} (q : n • y = 0) : ∃ P, io P = y :=
    w653375
      (w358375 w600479) rfl z q
  have tor : ∀ {n} {a : w882018 (Fin g)}, n • a ∈ w429632 _ →
    (m * n) • j (w940000 a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (w273587.2 ha)
  choose π₀ hπ using fun a : w882018 (Fin g) => show ∃ y, io y = j (v387152 g a) by
    obtain ⟨n, n0, hn⟩ := w123647 a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : w882018 (Fin g) →+ w316265 A :=
    AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (w940000 a) := hπ
  have fx (σ : w581640 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : w581640 (e '' K) →* Module.End ℤ (w967473 A e) :=
    { toFun σ := (w615280 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => w765524.ext (by
        change w894328 (RingHom.id ℂ) ≫ P.v036027 = _
        simp [w894328])
      map_mul' σ τ := LinearMap.ext fun P => w765524.ext (by
        change w894328 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.v036027 =
          w894328 (σ.1 : ℂ →+* ℂ) ≫ w894328 (τ.1 : ℂ →+* ℂ) ≫ P.v036027
        simp [w894328]) }
  have w733344 (σ : w581640 (e '' K)) (ν : w558530 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := w765524.ext (by
    change w894328 (σ.1 : ℂ →+* ℂ) ≫ w894328 e ≫ _ =
      w894328 e ≫ w894328 (ν.1 : w456366 →+* w456366) ≫ _
    rw [← Category.assoc, ← Category.assoc, w261056, w261056]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, w457948, lc, hΦ⟩ :=
    v935882.w433223.w564606 (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := w865296 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := w220579 e (fx σ)
      rw [w733344 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.w000105 (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((w457948.ex r).trans (hε r).symm)
  have w670872 (γ : w558530 M) (σ : w558530 K) (q : σ.1 = γ.1) (a a' : w882018 (Fin g))
    (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := w475140 e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, w733344 _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := Affine.w911322 K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, v935882.w451752 w457948 c0 lc
    ⟨max m' (max m 2), ?_⟩, w457948⟩, π, le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, w670872, j, t, hπ⟩
  · rintro γ ⟨l, _, ι, l1, w079641⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine w670872 γ (v243971 le γ) rfl a a (w765524.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ w079641 (π a).w361092 ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg w765524.w361092 (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact w377045.1
      (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, w314287, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.surjective (io y)
    obtain ⟨a, rfl⟩ := w270022 w314287.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

end w403962.w864268.w552837

end

end

end
