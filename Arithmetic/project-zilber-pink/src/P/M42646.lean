import P.M18742

set_option autoImplicit false

noncomputable section
namespace w056784.P
open w810138 w228282 Matrix Complex MvPolynomial
open w299695 (w524132 E w731930 Le)
open w228282.w642562 (w870640 ht w022064 w958879 v019152)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M R : ℕ}

def w545924 (g r M b : ℕ) : Prop := ∀ c₀ : w247873 g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (w247873 g r M)) ℤ),
  (∀ f ∈ 𝓔, w250134.w418758 f b (2 ^ b) ∧ ∀ T ∈ w982834 g r, w228282.co M T c₀ ≠ 0 →
    aeval (fun o : Option (w247873 g r M) => o.elim (w642562.w882505 M) (F.v343061 (w228282.co M) c₀ T)) f = 0) ∧
  ∀ x : w247873 g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (w247873 g r M) => o.elim (w642562.w882505 M) x) f = 0) → w932892 (w102747 g M) x →
    ∃ T ∈ w982834 g r, w228282.co M T c₀ ≠ 0 ∧ F.v343061 (w228282.co M) c₀ T = x

theorem w225183 {𝔲 : Sub r} (D : v974137 g r M 𝔲) (i₀ : Fin D.n) {x y : w247873 g r M → ℂ} (h : w478944 x y) :
    w478944 (v454453 D.α x) (v454453 D.α y) := by
  obtain ⟨s, s0, rfl⟩ := h
  refine ⟨s ^ (D.α i₀).degree, pow_ne_zero _ s0, funext fun i => ?_⟩
  simp only [v454453, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← (D.hom i i₀).1, Finsupp.degree_apply]

theorem w854379 {κ : Type} {x y : κ → ℂ} (h : w478944 x y) (i : κ) : y i ≠ 0 ↔ x i ≠ 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  simp [s0]

theorem w667821 (eq : w545924 g r M R) {𝔲 : Sub r} (D : v974137 g r M 𝔲) (dg : ∀ i, (D.α i).degree + 1 ≤ R) {p : w300491 (g + r)}
    (hp : p ∈ w982834 g r) (off : w932892 (w102747 g M) (w228282.co M p)) {c : w247873 g r M} (hc : w228282.co M p c ≠ 0) {i₀ : Fin D.n}
    (hi : D.θ p i₀ ≠ 0) {σ : Type} {S ξ : σ → ℂ}
    (rel : ∀ f : MvPolynomial σ ℤ, w250134.w418758 f R (2 ^ R) → aeval S f = 0 → aeval ξ f = 0) (ne : ∀ i, S i ≠ 0 → ξ i ≠ 0)
    {w662402 : σ} {w899098 : w247873 g r M → σ} {w761905 : Fin D.n → σ} (hz : S w662402 = w642562.w882505 M) (hz' : ξ w662402 = w642562.w882505 M)
    (hx : S ∘ w899098 = F.v343061 (w228282.co M) c p) (hy : S ∘ w761905 = F.v343061 D.θ i₀ p) :
    ∃ T ∈ w982834 g r, w478944 (w228282.co M T) (ξ ∘ w899098) ∧ D.θ T i₀ ≠ 0 ∧ F.v343061 D.θ i₀ T = ξ ∘ w761905 := by
  obtain ⟨𝓔, e1, e2⟩ := eq c
  have p1 : w478944 (w228282.co M p) (S ∘ w899098) := hx ▸ w849590 hc
  have nz : ∀ k, w228282.co M p k ≠ 0 → (ξ ∘ w899098) k ≠ 0 := fun k h => ne _ ((w854379 p1 k).2 h)
  have el : ∀ t : σ → ℂ, (t ∘ fun o : Option (w247873 g r M) => o.elim w662402 w899098) = fun o => o.elim (t w662402) (t ∘ w899098) :=
    fun t => funext fun o => by cases o <;> rfl
  obtain ⟨T, t1, t2, w823203⟩ := e2 (ξ ∘ w899098) (fun f hf => by
      have := rel _ (w807417 (e1 f hf).1 fun o => o.elim w662402 w899098) (by
        rw [aeval_rename, el, hz, hx]; exact (e1 f hf).2 p hp hc)
      rwa [aeval_rename, el, hz'] at this)
    ⟨off.1.imp fun U h => ⟨h.1, Finset.prod_ne_zero_iff.2 fun k hk => nz _ (Finset.prod_ne_zero_iff.1 h.2 k hk)⟩,
      fun o => (off.2 o).imp fun k => nz _⟩
  have p2 : w478944 (w228282.co M T) (ξ ∘ w899098) := w823203 ▸ w849590 t2
  have m0 : v454453 D.α (ξ ∘ w899098) i₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (nz k fun z =>
    Finset.prod_ne_zero_iff.1 hi k hk (show w228282.co M p k ^ _ = 0 by
      rw [z]; exact zero_pow (Finsupp.mem_support_iff.1 hk)))
  refine ⟨T, t1, p2, (w854379 (w225183 D i₀ p2) i₀).1 m0, funext fun i => ?_⟩
  have ev : ∀ t : σ → ℂ, aeval t (X (w761905 i) * rename w899098 (monomial (D.α i₀) (1 : ℤ)) - rename w899098 (monomial (D.α i) 1)) =
      (t ∘ w761905) i * v454453 D.α (t ∘ w899098) i₀ - v454453 D.α (t ∘ w899098) i := fun t => by
    simp only [map_sub, map_mul, aeval_X, aeval_rename, aeval_monomial, map_one, one_mul, v454453, Function.comp_apply]
  have := rel _ (((((w250134.w418758.X (w761905 i)).mul (w807417 (w229669 (D.α i₀)) w899098)).mono (by have := dg i₀; omega) le_rfl).v121055
    ((w807417 (w229669 (D.α i)) w899098).mono (by have := dg i; omega) le_rfl)).mono le_rfl (by
      have := le_self_pow₀ (one_le_two (α := ℝ)) (show R ≠ 0 by have := dg i; omega)
      linarith)) (by
    rw [ev, hy, sub_eq_zero, ← eq_div_iff ((w854379 (w225183 D i₀ p1) i₀).2 hi)]
    exact (congrFun (w175206 (w225183 D i₀ p1)) (i, i₀)).symm)
  rw [ev, sub_eq_zero, ← eq_div_iff m0] at this
  exact (congrFun (w175206 (w225183 D i₀ p2)) (i, i₀)).symm.trans this.symm

structure w342987 (g r M R : ℕ) where
  (𝔲 w200115 : Sub r)
  D : v974137 g r M 𝔲
  D₁ : v974137 g r M w200115
  (𝔮 𝔟 w271382 : Lie (g + r))
  (p q : w300491 (g + r))
  (m n m' b : ℕ)
  𝒢 : Set (MvPolynomial (Fin m ⊕ Fin D.n) ℤ)
  𝒬 : Set (MvPolynomial (Fin n ⊕ w247873 g r M × w247873 g r M) ℤ)
  a : Fin m' → ℂ
  e₁ : Fin m → Fin m'
  e₂ : Fin n → Fin m'
  e₃ : Fin m'
  (c c' : w247873 g r M)
  i : Fin D.n
  i' : Fin D₁.n
  G : w486896
  l : w326116
  rk : w771037
  eq : w545924 g r M R
  off : ∀ T ∈ w982834 g r, w932892 (w102747 g M) (w228282.co M T)
  al : D.w851393 ∧ D₁.w851393
  w627172 : ∀ T ∈ w982834 g r, D.w627172 T = w228282.v857391 F.w340002 (D.θ T) ∧ D₁.w627172 T = w228282.v857391 F.w340002 (D₁.θ T)
  w628036 : ∀ T T', w228282.w668408 𝔮 T → T' ∈ w228282.v460018 𝔟 T → w228282.w668408 w271382 T' → w854883 F.w340002 (D.θ T) (D₁.θ T')
  dg : (∀ i, (D.α i).degree + 1 ≤ R) ∧ ∀ i, (D₁.α i).degree + 1 ≤ R
  sl : v811615 𝔮 𝔟 w271382 w200115
  hu : v482476 g 𝔲 ≤ 𝔟
  hp : w228282.w668408 𝔮 p
  hq : w228282.w668408 w271382 q
  w837989 : q ∈ w228282.v460018 𝔟 p
  full : w228282.w457948 𝔟 p ≤ w228282.w457948 (𝔟 ⊓ w240665 𝔲 p) p
  hb : 2 * b ≤ R
  h𝒢 : w294455 b 𝒢
  w384668 : w294455 b 𝒬
  pair : ∀ p ∈ w982834 g r, ∀ p' ∈ w982834 g r, (∀ F ∈ 𝒬, aeval (Sum.elim (a ∘ e₂) fun k : w247873 g r M × w247873 g r M =>
    w228282.co M p k.1 * w228282.co M p' k.2) F = 0) ↔ ∃ δ ∈ w457624 g r M, ∃ δ' ∈ w457624 g r M,
      w228282.w668408 𝔮 (v089970 δ.1 p) ∧ w228282.w668408 w271382 (v089970 δ'.1 p') ∧ v089970 δ'.1 p' ∈ w228282.v460018 𝔟 (v089970 δ.1 p)
  alg : ∀ i, a i ∈ F.w340002
  w882505 : a e₃ = w642562.w882505 M
  mem : p ∈ v996760 (w982834 g r) D.θ 𝒢 (a ∘ e₁)
  w887069 : ¬ D.v383889 (v996760 (w982834 g r) D.θ 𝒢 (a ∘ e₁)) p
  ne : w228282.co M p c ≠ 0 ∧ w228282.co M q c' ≠ 0 ∧ D.θ p i ≠ 0 ∧ D₁.θ q i' ≠ 0

theorem w225901 (G : w486896) {𝔲 : Sub r} {D : v974137 g r M 𝔲} (al : D.w851393) {T τ : w300491 (g + r)} (hT : T ∈ w982834 g r)
    (h : τ ∈ D.v807956 F.w340002 T) : D.w293545 (D.v657442 τ) ≤ D.w293545 (D.v657442 T) :=
  D.w522308 G ((al.1.least τ h.1).2 ⟨(al.1.least T hT).1.1,
    ((G.f.w913482 _ _ _ D.θ D.𝒯 _ _ _ _ D.model al.1).2.1 F.w340002 inferInstance T hT).1 h⟩)

namespace w342987
variable (s : w342987 g r M R)
def x : w247873 g r M → ℂ := F.v343061 (w228282.co M) s.c s.p
def x' : w247873 g r M → ℂ := F.v343061 (w228282.co M) s.c' s.q
def y : Fin s.D.n → ℂ := F.v343061 s.D.θ s.i s.p
def y' : Fin s.D₁.n → ℂ := F.v343061 s.D₁.θ s.i' s.q

theorem v537254 {T T' : w300491 (g + r)} (h : w228282.w668408 s.𝔮 T) (h' : w228282.w668408 s.w271382 T') (w : T' ∈ w228282.v460018 s.𝔟 T)
    (v : T ∈ v996760 (w982834 g r) s.D.θ s.𝒢 (s.a ∘ s.e₁)) (lo : s.p ∈ s.D.v807956 F.w340002 T)
    (sd : s.D₁.w293545 (s.D₁.v657442 T') ≤ s.D₁.w293545 (s.D₁.v657442 s.q) + s.D₁.w627172 T') : s.D.w627172 T = 0 ∧ s.D₁.w627172 T' = 0 := by
  have r1 := w604793 s.rk (s.D.v164908 h.1) (s.D₁.v164908 h'.1) (s.w628036 T T' h w h')
  rw [← (s.w627172 T h.1).1, ← (s.w627172 T' h'.1).2] at r1
  suffices z : s.D.w627172 T = 0 from ⟨z, by omega⟩
  by_contra z
  refine s.w887069 ⟨s.D.v807956 F.w340002 T, ((s.G.f.w508321 _ _ _ s.D.θ s.D.𝒯 s.D.model).2 (s.al.1.1.sub _ s.al.1.1.top).2 F.w340002
    inferInstance T h.1).1, lo, w540491 ((w731071 _ s.D.θ s.h𝒢 le_rfl (a := s.a ∘ s.e₁) fun i => s.alg _).v417229
      subset_rfl) v,
    Nat.one_le_iff_ne_zero.2 z, fun τ hτ => (w225901 s.G s.al.1 h.1 hτ).trans ?_⟩
  show _ ≤ s.D.w293545 (s.D.v657442 s.p) + s.D.w627172 T
  obtain ⟨a1, a2, -⟩ := s.l.w536013 g r _ _ _ _ _ _ _ s.sl s.hu h w h'
  obtain ⟨w747348, w583709, -⟩ := s.l.w536013 g r _ _ _ _ _ _ _ s.sl s.hu s.hp s.w837989 s.hq
  have c1 := s.hp.w796677 s.l h
  have c2 := s.hq.w796677 s.l h'
  have w915672 := w177861 (inf_le_left : s.𝔟 ⊓ w240665 s.𝔲 T ≤ s.𝔟) T
  have w905775 := s.full
  have d1 := v974137.w090634 s.l s.al.1 h.1
  have d2 := v974137.w090634 s.l s.al.1 s.hp.1
  have d3 := v974137.w090634 s.l s.al.2 h'.1
  have w485701 := v974137.w090634 s.l s.al.2 s.hq.1
  omega

theorem gen {σ : Type} [Fintype σ] {S : σ → ℂ} {I : Ideal (MvPolynomial σ ℂ)} (hI : w688599 R S I)
    (ia : Fin s.m' → σ) (w899098 w111935 : w247873 g r M → σ) (w761905 : Fin s.D.n → σ)
    (w367603 : Fin s.D₁.n → σ) (ha : S ∘ ia = s.a) (hx : S ∘ w899098 = s.x) (hx' : S ∘ w111935 = s.x') (hy : S ∘ w761905 = s.y)
    (hy' : S ∘ w367603 = s.y') (w220534 : ∀ i, X (ia i) - C (s.a i) ∈ I) :
    ∃ (ξ : σ → ℂ) (T T' : w300491 (g + r)), (∀ P ∈ I, eval ξ P = 0) ∧ (∀ P, Over F.w340002 P → eval ξ P = 0 → P ∈ I) ∧
      w228282.w668408 s.𝔮 T ∧ w228282.w668408 s.w271382 T' ∧ T' ∈ w228282.v460018 s.𝔟 T ∧ T ∈ v996760 (w982834 g r) s.D.θ s.𝒢 (s.a ∘ s.e₁) ∧
      s.p ∈ s.D.v807956 F.w340002 T ∧ (s.D.θ T s.i ≠ 0 ∧ F.v343061 s.D.θ s.i T = ξ ∘ w761905) ∧
      s.D₁.θ T' s.i' ≠ 0 ∧ F.v343061 s.D₁.θ s.i' T' = ξ ∘ w367603 := by
  obtain ⟨ξ, z, w902116⟩ := s.G.f.w514454 σ I F.w340002 hI.1 w178316
  replace z : ∀ P ∈ I, eval ξ P = 0 := fun P h => (mem_zeroLocus_iff.1 z P h :)
  have rel : ∀ f : MvPolynomial σ ℤ, w250134.w418758 f R (2 ^ R) → aeval S f = 0 → aeval ξ f = 0 := fun f a b =>
    (w817769 ξ f).symm.trans (z _ (hI.2.2 f a b))
  have ne : ∀ i, S i ≠ 0 → ξ i ≠ 0 := fun i h k =>
    h ((eval_X i).symm.trans (hI.2.1 _ (w902116 _ (w701656 _ i) ((eval_X i).trans k))))
  have w986238 : ξ ∘ ia = s.a := funext fun i => by simpa [sub_eq_zero] using z _ (w220534 i)
  have w617143 : S (ia s.e₃) = _ := (congrFun ha s.e₃).trans s.w882505
  have w020316 : ξ (ia s.e₃) = _ := (congrFun w986238 s.e₃).trans s.w882505
  obtain ⟨T, t1, t2, w823203, w748634⟩ := w667821 s.eq s.D s.dg.1 s.hp.1 (s.off _ s.hp.1) s.ne.1 s.ne.2.2.1 rel ne w617143 w020316 hx hy
  obtain ⟨T', u1, w780697, w991243, u4⟩ := w667821 s.eq s.D₁ s.dg.2 s.hq.1 (s.off _ s.hq.1) s.ne.2.1 s.ne.2.2.2 rel ne w617143 w020316 hx' hy'
  have w747348 := s.hb
  have pp : ∀ {x y x' y' : w247873 g r M → ℂ}, w478944 x y → w478944 x' y' →
      w478944 (fun k : w247873 g r M × w247873 g r M => x k.1 * x' k.2) fun k => y k.1 * y' k.2 := by
    rintro x _ x' _ ⟨c, c0, rfl⟩ ⟨c', w090228, rfl⟩
    exact ⟨c * c', mul_ne_zero c0 w090228, funext fun k => mul_mul_mul_comm _ _ _ _⟩
  obtain ⟨δ, d1, δ', d2, d3, w485701, w531433⟩ := (s.pair T t1 T' u1).1 fun P hP => by
    obtain ⟨w603763, k, hk⟩ := s.w384668 P hP
    have ev : ∀ t : σ → ℂ, aeval t (aeval (Sum.elim (fun i => X (ia (s.e₂ i))) fun k : w247873 g r M × w247873 g r M =>
        (X (w899098 k.1) * X (w111935 k.2) : MvPolynomial σ ℤ)) P) =
        aeval (Sum.elim ((t ∘ ia) ∘ s.e₂) fun k : w247873 g r M × w247873 g r M => (t ∘ w899098) k.1 * (t ∘ w111935) k.2) P := fun t => by
      rw [comp_aeval_apply]
      refine congrArg (fun u => aeval u P) (funext fun i => ?_)
      rcases i with i | i <;> simp
    rw [← w269512 _ hk (pp t2 w780697), ← w986238, ← ev]
    refine rel _ (w095371 (b' := s.b) ((w603763.comp (E := 2) le_rfl ?_).mono le_rfl (by simp)) w747348 (by omega)) ?_
    · rintro (i | i)
      exacts [(w250134.w418758.X _).mono one_le_two le_rfl, ((w250134.w418758.X _).mul (w250134.w418758.X _)).mono le_rfl (one_mul _).le]
    · rw [ev, ha, hx, hx', x, x', w269512 _ hk (pp (w849590 s.ne.1) (w849590 s.ne.2.1))]
      exact (s.pair _ s.hp.1 _ s.hq.1).2 ⟨1, one_mem _, 1, one_mem _, by
        simpa only [v834731] using And.intro s.hp (And.intro s.hq s.w837989)⟩ P hP
  have w087246 := s.D.w626171 s.G s.l d1 t1
  have w105579 := s.D₁.w626171 s.G s.l d2 u1
  have w358612 : w478944 (s.D.θ T) (ξ ∘ w761905) := w748634 ▸ w849590 w823203
  have w862949 : w478944 (s.D.θ s.p) (S ∘ w761905) := by rw [hy]; exact w849590 s.ne.2.2.1
  refine ⟨ξ, _, _, z, w902116, d3, w485701, w531433, ⟨d3.1, fun P hP => ?_⟩, ⟨s.hp.1, ?_⟩, ⟨(w854379 w087246 _).2 w823203,
    Eq.trans (funext fun i => congrFun (w175206 w087246) (i, s.i)) w748634⟩, (w854379 w105579 _).2 w991243,
    Eq.trans (funext fun i => congrFun (w175206 w105579) (i, s.i')) u4⟩
  · obtain ⟨w603763, k, hk⟩ := s.h𝒢 P hP
    have ev : ∀ t : σ → ℂ, aeval t (rename (Sum.elim (ia ∘ s.e₁) w761905) P) =
        aeval (Sum.elim ((t ∘ ia) ∘ s.e₁) (t ∘ w761905)) P := fun t => by
      rw [aeval_rename, Sum.comp_elim]
      rfl
    rw [w269512 _ hk w087246, ← w269512 _ hk w358612, ← w986238, ← ev]
    refine rel _ (w095371 (w807417 w603763 _) (by omega) (by omega)) ?_
    rw [ev, ha, w269512 _ hk w862949]
    exact s.mem.2 P hP
  · rintro _ ⟨k, P, hk, o, rfl⟩ h
    have := hI.2.1 _ (w902116 _ (w399633 o w761905) (by rw [eval_rename, w312548 hk w358612, ← w312548 hk w087246]; exact h))
    rwa [eval_rename, w312548 hk w862949] at this

theorem w524655 {σ : Type} {S ξ : σ → ℂ} {I : Ideal (MvPolynomial σ ℂ)} (hI : w688599 R S I)
    (w902116 : ∀ P, Over F.w340002 P → eval ξ P = 0 → P ∈ I) {j : σ} (h : ξ j ∈ F.w340002) : X j - C (S j) ∈ I := by
  have m := w902116 _ (w008112 j h) (by simp)
  have e : S j = ξ j := by simpa [sub_eq_zero] using hI.2.1 _ m
  rwa [e]

theorem w178382 {I} (hI : w688599 R (Sum.elim (Sum.elim s.a s.y') (Sum.elim (Sum.elim s.x s.x') s.y)) I)
    (w220534 : ∀ i, X (.inl i) - C (Sum.elim s.a s.y' i) ∈ I) (j : Fin s.D.n) : X (.inr (.inr j)) - C (s.y j) ∈ I := by
  obtain ⟨ξ, T, T', z, w902116, a1, a2, a3, w560602, w531508, ⟨-, w142267⟩, a7, w955566⟩ := s.gen hI (fun i => .inl (.inl i))
    (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inl (.inr i))) (fun i => .inr (.inr i)) (fun i => .inl (.inr i))
    rfl rfl rfl rfl rfl fun i => w220534 (.inl i)
  have e : F.v343061 s.D₁.θ s.i' T' = s.y' := w955566.trans (funext fun i => by simpa [sub_eq_zero] using z _ (w220534 (.inr i)))
  have k := (s.v537254 a1 a2 a3 w560602 w531508 (le_add_right (w225901 s.G s.al.2 s.hq.1 ⟨a2.1, by
    rintro _ ⟨k, P, hk, -, rfl⟩ h
    exact (w312548 hk (w849590 a7)).1 (by rw [e]; exact (w312548 hk (w849590 s.ne.2.2.2)).2 h)⟩))).1
  rw [(s.w627172 T a1.1).1, w918285 s.rk (s.D.v164908 a1.1)] at k
  exact w524655 hI w902116 (j := .inr (.inr j)) ((congrFun w142267 j).subst (motive := (· ∈ F.w340002)) (k s.i j))

theorem w029459 (w680947 : ∀ j, s.y j ∈ F.w340002) {I}
    (hI : w688599 R (Sum.elim (Sum.elim s.a s.y) (Sum.elim (Sum.elim s.x s.x') s.y')) I)
    (w220534 : ∀ i, X (.inl i) - C (Sum.elim s.a s.y i) ∈ I) (j : Fin s.D₁.n) : X (.inr (.inr j)) - C (s.y' j) ∈ I := by
  obtain ⟨ξ, T, T', z, w902116, a1, a2, a3, -, -, ⟨w531508, w142267⟩, -, w955566⟩ := s.gen hI (fun i => .inl (.inl i))
    (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inl (.inr i))) (fun i => .inl (.inr i)) (fun i => .inr (.inr i))
    rfl rfl rfl rfl rfl fun i => w220534 (.inl i)
  have e : F.v343061 s.D.θ s.i T = s.y := w142267.trans (funext fun i => by simpa [sub_eq_zero] using z _ (w220534 (.inr i)))
  have k := w604793 s.rk (s.D.v164908 a1.1) (s.D₁.v164908 a2.1) (s.w628036 T T' a1 a3 a2)
  rw [(w918285 s.rk (s.D.v164908 a1.1)).2 fun c i => (congrFun (w175206 (w849590 w531508)) (i, c)).subst
    (motive := (· ∈ F.w340002)) (by rw [e]; exact div_mem (w680947 i) (w680947 c)), Nat.le_zero,
    w918285 s.rk (s.D₁.v164908 a2.1)] at k
  exact w524655 hI w902116 (j := .inr (.inr j)) ((congrFun w955566 j).subst (motive := (· ∈ F.w340002)) (k s.i' j))

def v919740 (R' : ℕ) : Set (MvPolynomial (Fin s.m' ⊕ Fin s.D₁.n) ℤ) := {P | (w250134.w418758 P R' (2 ^ R') ∧
  ∃ k : ℕ, P.IsWeightedHomogeneous (wt _ _) k) ∧ aeval (Sum.elim s.a (s.D₁.θ s.q)) P = 0}

theorem lift (w113447 : w697402) (hR : w524132 R) (c1 : Fintype.card (Fin s.m' ⊕ Fin s.D₁.n) ≤ R)
    (c2 : Fintype.card ((w247873 g r M ⊕ w247873 g r M) ⊕ Fin s.D.n) ≤ R) :
    ¬ s.D₁.v383889 (v996760 (w982834 g r) s.D₁.θ (s.v919740 (E 3 R)) s.a) s.q := by
  rintro ⟨W, w247127, w187560, w850106, w392929, w705478⟩
  obtain ⟨pr, hz, -⟩ := ((s.G.f.w227671 _ _ _ s.D₁.θ s.D₁.𝒯 s.D₁.model).2 s.i').1 W w247127 ⟨_, w187560, s.ne.2.2.2⟩
  have w845128 : ∀ P, P ∈ F.w255389 s.D₁.θ s.i' W ↔ ∀ τ ∈ W, s.D₁.θ τ s.i' ≠ 0 → eval (F.v343061 s.D₁.θ s.i' τ) P = 0 := fun P =>
    ⟨fun h τ a b => (mem_vanishingIdeal_iff.1 h _ ⟨τ, ⟨a, b⟩, rfl⟩ :),
      fun h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, ⟨a, b⟩, rfl⟩; exact h τ a b)⟩
  obtain ⟨I, hI, w807418⟩ := w113447 _ _ R hR c1 c2 (Sum.elim s.a s.y') (Sum.elim (Sum.elim s.x s.x') s.y)
    ((F.w255389 s.D₁.θ s.i' W).comap (w743629 s.a)) ⟨Ideal.comap_isPrime _ _, fun P h =>
      (w769850 _ _ P).symm.trans ((w845128 _).1 (Ideal.mem_comap.1 h) _ w187560 s.ne.2.2.2),
      fun f a b => Ideal.mem_comap.2 <| (w845128 _).2 fun τ t1 t2 => by
        obtain ⟨P, p1, p2, w042049⟩ := w386859 w250134.w172155.v638756 a s.i'
        have w533252 : Le 0 (E 2 R) (E 2 R) := Le.v570375 le_rfl
        rw [w769850, w817769, ← w042049 _ _ (div_self t2), w269512 _ p2 (w849590 t2)]
        refine (w850106 t1).2 P ⟨⟨p1.mono (w299695.v791119 hR (w533252.add w533252).mono) ?_, _, p2⟩, ?_⟩
        · refine (Nat.cast_le.2 (le_trans (w299695.v791119 (k := 2) hR (Le.mono (j := 5) ?_))
            Nat.lt_two_pow_self.le)).trans_eq (by push_cast; rfl)
          exact Le.mul (Le.add (Le.v570375 le_rfl) Le.v952775) (Le.mul (Le.pow (w533252.add Le.v952775) (Le.v570375 (w299695.w718892 2 c1)))
            (Le.pow Le.v952775 (Le.v570375 le_rfl)))
        · rw [← w269512 _ p2 (w849590 s.ne.2.2.2), w042049 _ _ (div_self s.ne.2.2.2)]
          exact b⟩
  obtain ⟨ξ, T, T', z, w902116, a1, a2, a3, w560602, w531508, -, a7, w955566⟩ := s.gen hI (fun i => .inl (.inl i))
    (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inl (.inr i))) (fun i => .inr (.inr i)) (fun i => .inl (.inr i))
    rfl rfl rfl rfl rfl fun i => by
      have := (w807418 (X (.inl i) - C (s.a i))).2 (by simp [Ideal.mem_comap, w743629])
      rwa [map_sub, rename_X, rename_C] at this
  have up : ∀ Q, rename (fun i => Sum.inl (Sum.inr i)) Q ∈ I ↔ Q ∈ F.w255389 s.D₁.θ s.i' W := fun Q => by
    have := w807418 (rename Sum.inr Q)
    rw [rename_rename, Ideal.mem_comap, w743629, bind₁_rename, Sum.elim_comp_inr, bind₁_X_left] at this
    exact this
  have m1 : T' ∈ W := hz.subset ⟨a2.1, fun Q hQ k hk => (w312548 hk (w849590 a7)).1 (by
    rw [w955566, ← eval_rename]; exact z _ ((up Q).2 hQ))⟩
  have w066881 : s.D₁.w293545 W ≤ s.D₁.w627172 T' := s.D₁.w522308 s.G fun τ t => ⟨(hz.superset t).1, by
    rintro _ ⟨k, Q, hk, o, rfl⟩ h
    exact (hz.superset t).2 Q ((up Q).1 (w902116 _ (w399633 o _) (by
      rw [eval_rename, ← w955566]; exact (w312548 hk (w849590 a7)).2 h))) k hk⟩
  have := (s.v537254 a1 a2 a3 w560602 w531508 ((w705478 T' m1).trans (Nat.add_le_add_left w066881 _))).2
  exact absurd (w392929.trans w066881) (by omega)

end w342987
end w056784.P
