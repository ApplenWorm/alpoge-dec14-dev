import P.M59316

set_option autoImplicit false
noncomputable section
namespace w581521.w323815.N
open Matrix w581521.w380013 w581521.w380013.w559729 w581521.w380013.K w581521.w380013.A w581521.w380013.w990750
open w933418 (v921748 w289150 w940399 v159054 v083616 w277309 Over w694117 v209447)
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : v568754 C p} {d M : ℕ} {a b : w289150 e.v C e.s 3} {α β : w427199 D.n ℚ}
  {x : a.R →+* e.v.V} {k : w427199 e.s.N e.v.V} {y y' : w295602 D.n ℝ} {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {φ : a.R →+* a.R}
  {G : w427199 e.s.N a.R}

variable (a) in
def w335949 {B : Type} [CommRing B] (ι : a.R →+* B) (w662836 : (B →+* e.v.V) → w295602 D.n ℝ → w427199 D.n ℚ → Prop) (g : Fin (C.r 3) → B) (i : Fin (C.r 3))
    (f : Fin (C.r 3) → a.R) : Prop := ∀ (s : B →+* a.R) φ x y E, ∀ γ ∈ D.w499190 3, s.comp ι = .id _ → Lift p φ → x (s (g i)) ≠ 0 →
  (∀ l, s (g l) = s (g i) * φ (f l)) → a.w662836 x y E → w662836 (x.comp s) y (e.δ * w277309 γ.1) → w933418.w196953 e.v C (e.δ * w277309 γ.1) y
variable (e) in
def w230289 : Prop := ∀ a ∈ e.𝒜 3, ∃ i f, ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B), ∃ w662836 g κ ε, v209447 a i f ∧
  w933418.w129986 a ι w662836 g κ ε i (w624951 e) ∧ w933418.w803681 a a ι w662836 g i f ∧ w335949 a ι w662836 g i f
theorem w233749 {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsIntegrallyClosed R] {η : R →+* S} (j : Function.Injective η)
    {v z : S} (r : IsRegular v) (h : v ∈ η.range) (h' : v * z ∈ η.range) (i : η.IsIntegralElem z) : ∃ y, η y = z := by
  obtain ⟨v, rfl⟩ := h
  obtain ⟨w, q⟩ := h'
  obtain ⟨P, m, u⟩ := i
  have := j.nontrivial
  have i := IsFractionRing.injective R (FractionRing R)
  have n : algebraMap R (FractionRing R) v ≠ 0 := (map_ne_zero_iff _ i).2 fun t => r.ne_zero (t ▸ map_zero η)
  have s := Polynomial.scaleRoots_eval₂_mul (p := P) η z v
  rw [u, mul_zero, ← q, Polynomial.eval₂_at_apply, map_eq_zero_iff _ j] at s
  have t := Polynomial.scaleRoots_eval₂_mul (p := P) (algebraMap R (FractionRing R)) (algebraMap _ _ w / algebraMap _ _ v) v
  rw [mul_div_cancel₀ _ n, Polynomial.eval₂_at_apply, s, map_zero] at t
  obtain ⟨y, c⟩ := IsIntegrallyClosed.isIntegral_iff.1 ⟨P, m, (mul_eq_zero.1 t.symm).resolve_left (pow_ne_zero _ n)⟩
  rw [eq_div_iff n, ← map_mul, mul_comm] at c
  exact ⟨y, r.left ((map_mul η _ _).symm.trans ((congrArg η (i c)).trans q))⟩
theorem w319708 (o : (v157470 a φ G).v364617 p e.H e.μ ⊤) (h : x.comp φ = e.σ'.comp x ∧ G.map x * k = k.map e.σ' * e.G₀) : w996845 a φ G x k :=
  ⟨1, h.1 ▸ w803677 (e.K.v122109 o (v592540 (e := e) e.pad) _) _ _, h.2.trans (one_mul _).symm⟩
theorem w313095 {g : w427199 e.s.N ℂ} : (∃ g' ∈ w476069.G e.H ⊤ (⊤ : Subring ℂ), w237790 p e.H e.μ ℂ * g = (p : ℂ) • g') ↔ g ∈ w476069.G e.H ⊤ ⊤ := by
  have n : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have t : ∀ u, e.H.w857491 e.μ u ∈ w476069.G e.H ⊤ (⊤ : Subring ℂ) := fun u =>
    Submonoid.mem_sup_left (Submonoid.subset_closure ⟨_, u, trivial, trivial, rfl⟩)
  have q : w237790 p e.H e.μ ℂ = (p : ℂ) • e.H.w857491 e.μ (Units.mk0 _ n)⁻¹ := by
    rw [w692049.w555103.w857491, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    have := abs_le.1 (w990750.w569586 e.tow681938 i)
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ n]
    simp [div_eq_mul_inv]
  rw [q, smul_mul_assoc]
  refine ⟨fun ⟨g', u, w⟩ => ?_, fun h => ⟨_, mul_mem (t _) h, rfl⟩⟩
  have := mul_mem (t (Units.mk0 _ n)) u
  rwa [← smul_right_injective _ n w, ← mul_assoc, show e.H.w857491 e.μ (Units.mk0 _ n) * e.H.w857491 e.μ (Units.mk0 _ n)⁻¹ = 1 from
    (diagonal_mul_diagonal _ _).trans (congrArg diagonal (funext fun i => by
      rw [← Units.val_mul, ← mul_zpow, mul_inv_cancel, _root_.one_zpow, Units.val_one])), one_mul] at this
variable (t : w704127 e) (cr : w230289 e)
include t cr
theorem w237472 : w213904 e := fun a m φ l => by
  obtain ⟨i, f, B, _, ι, w662836, g, κ, ε, co, w255345, cg, -⟩ := cr a m
  obtain ⟨b, m', h, η, ψ, Γ, n, lc, -, o, -, u, a1, a2⟩ := w866626 t m co w255345 cg
  obtain ⟨G, φ', o', l', c, Y, w, q⟩ := (use t.ext.1 t.ext.2 _ _ _ (v157470 a φ 0) _ η (w254398 m) w076561 (w510753 m) h o
    ⟨v180813, lc.2.1, lc.2.2.2.1, fun z => let ⟨r, k, q⟩ := lc.2.2.1 z; ⟨k, r, q⟩⟩ lc.1.1).2 a1 a2 φ l
  refine ⟨G, o', h, n, fun x k ⟨d, α, c₁, c₂, E, c₃, c₄⟩ v => ?_⟩
  obtain ⟨x', rfl, -⟩ := lc.2.2.2.2.2 _ x e.pad.2 v
  simpa using ((w319708 o (u x' k ⟨d, α, c₁, c₂, E, lc.2.2.2.2.1 _ _ _ c₃, c₄⟩)).lift m' (w803677 w _ _)).v105279 m' m lc.1.2 c (w261492.2 q)
theorem v929462 : w925180 e.H e.μ e.G₀ ∧ ∀ M, ∀ a ∈ e.𝒜 M, ∀ x k, v522024 a x k → ∀ φ, Lift p φ → IsUnit (x (w644965 e.H e.μ (w389865 a φ))) := by
  have ex := w237472 t cr
  obtain ⟨i, f, B, _, ι, w662836, g, κ, ε, co, w255345, cg, -⟩ := cr _ e.w060248.1
  obtain ⟨b, m', h, η, ψ, Γ, -, lc, -, o, fl, u, -⟩ := w866626 t e.w060248.1 co w255345 cg
  obtain ⟨x, ⟨k, z⟩, -⟩ := den m' 1 (w844389 m').not_dvd_one
  have v := z.v905798 m'
  have i : v601406 e fun a x _ => ∀ φ, Lift p φ → IsUnit (x (w644965 e.H e.μ (w389865 a φ))) := fun _ _ a m b m' η g d α w v o x k _ =>
    ⟨fun s ψ l => (w491813 m).elim fun φ l' => (w408059 ex m m' w v o l' l).1 (s φ l'),
      fun s φ l => (w491813 m').elim fun ψ l' => (w408059 ex m m' w v o l l').2 (s ψ l')⟩
  refine ⟨?_, fun M a m x' k' w => (w670196 i m w).2 ((w670196 i e.w060248.1 (z.map m' e.w060248.1 (Nat.coprime_one_left p) w150567 lc.1.2)).1
    fun φ l => (w408059 ex m' e.w060248.1 (Nat.coprime_one_left p) w150567 lc.1.2 o.pad.2 l).1 (IsUnit.map x ?_))⟩
  · rw [← nonsing_inv_mul_cancel_left _ e.G₀ (w433939 (w179757 v.1 e.σ')), ← (u x k z).2]
    exact w318516 (v165967 (w384863 v.2 _) (w433939 (w179757 v.1 e.σ'))) (w318516 (w384863 fl x) v.2)
  · rw [(w007888 ex m' o.pad.2).v584265 m' ⟨o, 1, (w844389 m').not_dvd_one, fun x k z _ => w319708 o (u x k z)⟩]
    exact (use e.can e.lt.2.2 _ _ _ o b.R).2.2.2.1 fl
variable (m : a ∈ e.𝒜 3) (l : Lift p φ)
include m l
theorem v121985 (fl : w925180 e.H e.μ (w389865 a φ)) (h : a.w662836 x y E) :
    ∃ γ ∈ D.w499190 3, w933418.w196953 e.v C (e.δ * w277309 γ.1) y ∧ w933418.w588642 a a p φ (w389865 a φ) (e.δ * w277309 γ.1) x y := by
  have ex := w237472 t cr
  obtain ⟨i, f, B, _, ι, w662836, g, κ, ε, co, w255345, cg, w733864⟩ := cr a m
  obtain ⟨b, m', r, η, ψ, Γ, -, lc, ⟨s, ε', n, u, w, s1, s2, ⟨v, v1, v2, v3⟩, w886459, c1⟩, o, -, z, -⟩ := w866626 t m co w255345 cg
  have c : ψ.comp η = η.comp φ := RingHom.ext fun r => (den m').eq e.pad.1 w951349 v180813 fun x ⟨k, q⟩ =>
    (DFunLike.congr_fun (z x k q).1 _).trans (DFunLike.congr_fun (w609940 ex m ⟨(v929462 t cr).1, t.w502884.1⟩ l fl
      (q.map m' m (Nat.coprime_one_left p) w150567 lc.1.2)).1 r).symm
  obtain rfl := ((w007888 ex m l).pull m' m c lc.1 o.pad.2).v584265 m' ⟨o, 1, (w844389 m').not_dvd_one, fun x k q _ => w319708 o (z x k q)⟩
  obtain ⟨-, w293545, w912599, -, -, w424676⟩ := e.w225675 p _ _ _ Fact.out (w510753 m)
  have w842588 := (w424676 _ η _ ⟨v180813, lc.2.1, lc.2.2.2.1, fun z => let ⟨r, k, q⟩ := lc.2.2.1 z; ⟨k, r, q⟩⟩).2.1
  have c' : ∀ r, ψ (η r) = η (φ r) := DFunLike.congr_fun c
  rw [(sup_eq_left (a := η.range)).2 (Subring.closure_le.2 (Set.range_subset_iff.2 fun l => ⟨_, (c' (f l)).symm⟩))] at v1 v3
  choose s₀ hs using fun z => w233749 w842588 v2 v1 (v3 z) (s1 ▸ (w255345.1.to_isIntegral z).map s)
  obtain ⟨s₀, rfl⟩ : ∃ s₀ : B →+* a.R, η.comp s₀ = s := ⟨⟨⟨⟨s₀, w842588 (by simp [hs])⟩, fun _ _ => w842588 (by simp [hs])⟩, w842588 (by simp [hs]),
    fun _ _ => w842588 (by simp [hs])⟩, RingHom.ext hs⟩
  replace s1 : s₀.comp ι = .id _ := RingHom.ext fun r => w842588 (DFunLike.congr_fun s1 r)
  replace s2 : ∀ l, s₀ (g l) = s₀ (g i) * φ (f l) := fun l => w842588 ((s2 l).trans (by rw [map_mul, c']; rfl))
  have h' : a.w662836 ((x.comp s₀).comp ι) y E := (congrArg x.comp s1).symm ▸ h
  obtain ⟨_, ⟨γ, g1, γ', g2, rfl⟩, -, q⟩ := w886545 w255345 h'
  replace q := q _ (inv_mem g2)
  rw [← mul_assoc, ← show w430843 _ = _ * w277309 _ from w697218 _ γ', inv_mul_cancel, w658983, one_mul] at q
  obtain ⟨s', j⟩ := v477196 w255345 q
  obtain ⟨E', h₂⟩ := w986271 (ψ := x.comp φ) (s := s' * x (s₀ (g i))) co m ((t.hh ⟨γ, g1, 1, one_mem _,
    ((congrArg (· * _) w658983).trans (one_mul _)).symm⟩).1.2.1.2 y (w238020 h).choose_spec.1) fun l => (j l).trans (by
      rw [RingHom.comp_apply, s2 l, map_mul, MulMemClass.coe_mul, mul_assoc]; rfl)
  refine ⟨γ, g1, w733864 s₀ φ x y E γ g1 s1 l (v343061 co w255345 q h₂).1 s2 h q, E, E', h, h₂, smul_right_injective _
    (pow_ne_zero ε' (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0)) ?_⟩
  refine (smul_comm _ _ _).trans ?_
  simp only [c1 _ _ _ _ _ _ q h' h₂, ← Matrix.smul_mul]
  refine congrArg (· * E) (Matrix.ext fun i j => ?_)
  have : p * ∑ k, s₀ (u k) * φ (w k i j) = p ^ ε' * w389865 a φ i j := w842588 (by simpa [Matrix.sum_apply, c'] using congrFun₂ w886459 i j)
  simpa [Matrix.sum_apply] using congrArg (e.v.V.subtype.comp x) this
theorem w733495 (w503544 : w837439) (w514042 : w934137 D e.δ) (fl : w925180 e.H e.μ (w389865 a φ)) (c : d.Coprime p) (u : w940399 D D d α) (h : a.w662836 x (v159054 α e.c) E) :
    ∃ γ ∈ D.w499190 3, ∃ β', w940399 D D d β' ∧ e.δ * w277309 γ.1 * α = β' * e.δ ∧ w933418.w588642 a a p φ (w389865 a φ) (e.δ * w277309 γ.1) x (v159054 α e.c) := by
  obtain ⟨k, o⟩ := w787023 m c u h
  have o' : v522024 a x k := ⟨d, α, c, u, o⟩
  obtain ⟨α', β, a1, a2, a3, w560602, E₁, E', o₁, o₂, q⟩ := t.w059429 a m x d α k c u o
  obtain ⟨r1, r2⟩ := w609940 (w237472 t cr) m ⟨(v929462 t cr).1, t.w502884.1⟩ l fl o'
  obtain ⟨γ, g, -, E₂, E₂', w165681, w665457, q'⟩ := v121985 t cr m l fl h
  obtain ⟨γ₂, g₂, -, rfl⟩ := ((a.fr _ _ _ (r1 ▸ o₂)).2.2 _ _).1 w665457
  rw [← r2, mul_nonsing_inv_cancel_right _ _ (w433939 (o'.v905798 m).1), v584265 m o₁ w165681, ← w743427, Matrix.mul_assoc, ← w728465] at q
  have tm : ∀ {α β}, w934137 D α → w934137 D β → w934137 D (α * β) := fun s s' z w => by rw [← mulVec_mulVec, s' z w, s z w]
  have := (w503544 D C).2 _ _ _ _ _ _ _ (a.fr _ _ _ w665457).2.1 (w138600 (w316940 g₂) w560602.1) (t.hh ⟨γ, g, 1, one_mem _,
    ((congrArg (· * _) w658983).trans (one_mul _)).symm⟩).1 (tm ((w503544 D C).1 _ g₂) a3) (tm w514042 ((w503544 D C).1 _ g))
    (smul_right_injective _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0) (q.trans q'.symm))
  exact ⟨γ, g, w430843 γ₂ * α', one_mul d ▸ w138600 (w316940 g₂) a1, by rw [← this, mul_assoc, a2, mul_assoc], E₂, E₂', w165681, w665457, q'⟩
theorem v981642 (ind : w226838) (inc : ∀ (R k k' : Type) [CommRing R] [IsDomain R] [Field k] [Field k'] (x : R →+* k) (x' : R →+* k') g,
    w590302 p R → Lie.v298013 e.H.L g → g.map x ∈ w476069.G e.H ⊤ ⊤ → g.map x' ∈ w476069.G e.H ⊤ ⊤) :
    ∃ g ∈ w476069.G e.H ⊤ (⊤ : Subring ℂ), w321856 e ((w389865 a φ).map x) = (p : ℂ) • g := by
  have ex := w237472 t cr
  obtain ⟨g, u, q⟩ := (w007888 ex m l).1.wn
  have z : ∀ x : a.R →+* e.v.V, w321856 e ((w389865 a φ).map x) = w237790 p e.H e.μ ℂ * g.map (e.v.V.subtype.comp x) := fun x =>
    (congrArg (Matrix.map · (e.v.V.subtype.comp x)) q).trans (Matrix.map_mul.trans (by rw [w449680]))
  obtain ⟨x', ⟨k, o⟩, -⟩ := den m 1 (w844389 m).not_dvd_one
  have := (e.w225675 p _ _ _ Fact.out (w510753 m)).2.1
  refine z x ▸ w313095.2 (inc _ _ _ (e.v.V.subtype.comp x') _ g v180813 u.1 (w313095.1 (z x' ▸ ?_)))
  obtain ⟨Y, w, s⟩ := o.w165243 ex m l
  have v := (w254398 m).w609755 Fact.out (v592540 (e := e) e.pad) w.1 w
  have y := inc _ _ _ (IsLocalRing.residue _) e.v.V.subtype Y e.pad v.1.1 (by
    refine Set.mem_of_eq_of_mem (sub_eq_zero.1 ((congrArg _ (map_one (IsLocalRing.residue _).mapMatrix).symm).trans ((map_sub (RingHom.mapMatrix _) Y 1).symm.trans ?_))) (one_mem _)
    exact Matrix.ext fun i j => (IsLocalRing.residue_eq_zero_iff _).2 fun n => w951349 (isUnit_of_dvd_unit (v.2 i j) n))
  have r := w433939 (o.v905798 m).1
  obtain ⟨d, α, c, u, o⟩ := o
  obtain ⟨-, β, -, -, -, w560602, E, E', o₁, o₂, q⟩ := t.w059429 a m x' d α k c u o
  obtain ⟨g₁, i₁, rfl⟩ := e.F.w857745 _ _ a m a m _ _ _ _ _ _ o₁ o₂
  obtain ⟨g₂, i₂, q₂⟩ := ind D _ _ e.H p 1 β _ E e.hH.2.1.symm e.hH.1 Fact.out e.K.hp.2 ((pow_one p).symm ▸ w560602.1) w560602.2.1
    (a.fr _ _ _ o₁).2.1
  rw [Matrix.mul_assoc, show E * v083616 β = g₂ * E from q₂, ← Matrix.mul_assoc, ← Matrix.smul_mul] at q
  refine ⟨_, mul_mem y (mul_mem i₁ i₂), ?_⟩
  rw [← mul_smul_comm, w458016 o₁ q, ← mul_nonsing_inv_cancel_right k ((w389865 a φ).map x') r, s, mul_assoc Y, map_mul]
  rfl
omit m l
theorem v254319 (w503544 : w837439) (w514042 : w934137 D e.δ) (ind : w226838) (inc : ∀ (R k k' : Type) [CommRing R] [IsDomain R] [Field k] [Field k']
    (x : R →+* k) (x' : R →+* k') g, w590302 p R → Lie.v298013 e.H.L g → g.map x ∈ w476069.G e.H ⊤ ⊤ → g.map x' ∈ w476069.G e.H ⊤ ⊤) :
    w933418.w702175 e.v C e.s e.H e.𝒜 w389865 e.c e.δ :=
  have ex := w237472 t cr
  { w139163 := fun _ _ m _ => w139163 ex m
    iso := fun _ _ m _ m' _ m'' ι j s s' _ _ => v939934 ex m m' m'' ι j s s'
    nat := fun _ _ _ m _ m' _ _ _ _ w v o _ => v284890 ex m m' w v o
    ord := fun _ m _ l f _ _ _ => v121985 t cr m l (w142278.1 f)
    can := fun _ _ m _ _ _ _ l o h => v745273 ex m l o (w141672 (e := e) ▸ h)
    w786356 := fun _ _ m _ _ => w786356 ex m
    hs := fun _ _ m φ _ _ _ _ l c u o => (w787023 m c u o).elim fun _ z => w141672 (e := e) ▸ (v929462 t cr).2 _ _ m _ _ ⟨_, _, c, u, z⟩ φ l
    w733495 := fun _ m _ _ _ _ _ l f => w733495 t cr m l w503544 w514042 (w142278.1 f)
    inr := fun M a m φ x l => by
      obtain ⟨-, b, m', j, s⟩ := e.F.w499190 M a m
      obtain ⟨ψ, h⟩ := w486348 j φ
      have l' := v220345 j l h
      change ∃ g ∈ _, w321856 e ((w389865 a φ).map x) = _
      rw [(w007888 ex m l).v584265 m ((w007888 ex m' l').pull m m' (RingHom.ext fun f => (h f).symm) s l)]
      exact v981642 t cr m' l' (x := x.comp j.toRingHom) ind inc }

end w581521.w323815.N
