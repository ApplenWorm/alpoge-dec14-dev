import P.M94037
import P.M41422

section

noncomputable section
namespace w403962.w820376.w552837
open MvPolynomial w357961 w357961.w560388.w846893 w820376.w057328
  w413887
open w357961.w080701 (w702044)

section w062003
variable {γ ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem w377777 (c : γ → S) (x : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) : f (w002467 c x P) =
    w002467 (f ∘ c) (f ∘ x) P :=
  RingHom.congr_fun (w494645.w629416 f c x) P

theorem w885139 (c : γ → S) (x : ι → S') (P : MvPolynomial (γ ⊕ ι) ℤ) : eval₂ f x
    (w408800.v126221.subst c P) =
    w002467 (f ∘ c) x P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [eq_intCast C a, w408800.v126221.subst, map_intCast, map_intCast,
             ← coe_eval₂Hom, map_intCast]
  | add P Q hP hQ => simp only [w408800.v126221.subst, map_add, eval₂_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [w408800.v126221.subst, map_mul, eval₂_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [w002467]

theorem v532875 (c : γ → S) (P : MvPolynomial (γ ⊕ ι) ℤ) : (w408800.v126221.subst c P).map
    f =
    w408800.v126221.subst (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [w408800.v126221.subst]
  | add P Q hP hQ => simp only [w408800.v126221.subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [w408800.v126221.subst, map_mul] at *
    rw [hP]
    rcases v with v | v <;> simp

theorem w021125 (c : γ → S) (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) : pderiv l
    (w408800.v126221.subst c P) =
    w408800.v126221.subst c (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [w408800.v126221.subst]
  | add P Q hP hQ => simp only [w408800.v126221.subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [w408800.v126221.subst, map_mul, map_add, Derivation.leibniz, smul_eq_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [pderiv_X, Pi.single_apply, apply_ite (aeval _)]

theorem w355055 {σ ν : Type} [Fintype ν] [DecidableEq ν] (c : γ → S) (x : σ ⊕ ν → S')
    (ρ : ν → MvPolynomial (γ ⊕ σ ⊕ ν) ℤ) : eval₂ f x (v882934
        fun i => w408800.v126221.subst c (ρ i)) =
      (Matrix.of fun i j => w002467 (f ∘ c) x (pderiv (.inr (.inr j)) (ρ i))).det := by
  rw [v882934, ← coe_eval₂Hom, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j =>
      (congrArg (eval₂ f x) (w021125 c _ _)).trans (w885139 f c x _))

theorem w895456 {Φ : Type} {s : ℕ} {𝓜 : w759676.w972680 γ s Φ Unit} {c : γ → S} {T : Fin s
    → S} {Θ : S}
    {v : Φ → S}
    (h : w957938.w320435 𝓜 c T Θ v) : w957938.w320435 𝓜 (f ∘ c) (f ∘
        T) (f Θ) (f ∘ v) := by
  have root : ∀ a, f (w678977 c T Θ a) = w678977 (f ∘ c) (f ∘ T) (f Θ) a :=
      fun a => by
    rw [w678977, Polynomial.hom_eval₂, w494645.w629416]
    rfl
  exact ⟨w377777 f c T _ ▸ h.1.map f, by rw [← root, h.2.1, map_zero],
    fun g => by rw [← root, ← h.2.2, map_mul, w377777]; rfl⟩

theorem w843271 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (h : w215010 I c) :
    w215010 I (f ∘ c) := fun g hg => by
  have := congrArg f.toIntAlgHom (h g hg)
  rwa [map_zero, comp_aeval_apply] at this

theorem w208855 {σ ν : Type} (c : γ → S) (x : σ ⊕ ν → S) (R : MvPolynomial (γ ⊕ σ) ℤ) :
    w002467 c x (rename (Sum.map id .inl) R) = w002467 c (x ∘ .inl) R := by
  rw [w002467, coe_eval₂Hom, eval₂_rename]
  exact congrArg (eval₂ _ · R) (funext fun v => by rcases v with v | v <;> rfl)

theorem w547909 {σ ν : Type} [Fintype σ] [Fintype ν] (c : γ → S) (x w : σ ⊕ ν → S)
    (R : MvPolynomial (γ ⊕ σ) ℤ) :
    ∑ l, w002467 c x (pderiv (.inr l) (rename (Sum.map id .inl) R)) * w l =
      ∑ l, w002467 c (x ∘ .inl) (pderiv (.inr l) R) * w (.inl l) := by
  classical
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (f := fun l : ν => _) fun l _ => ?_, add_zero]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [← w208855, ← pderiv_rename (Sum.map_injective.2
        ⟨Function.injective_id, Sum.inl_injective⟩)]
    rfl
  · rw [pderiv_eq_zero_of_notMem_vars fun h => ?_, map_zero, zero_mul]
    obtain ⟨_ | _, -, e⟩ := mem_vars_rename _ _ h <;> cases e

theorem v760179.spec {Φ : Type} {v : Φ → S} {b : Bool} {μ : Option (Φ × (Bool × Bool → ℤ))}
    {y : S × S × ℤ × ℤ}
    (h : v760179 v b μ y) (u : Bool × Bool → Sˣ) :
    y.2.1 * μ.elim 0 (w864373 v u) = y.1 *
        (u (false, b) ^ y.2.2.1 * u (true, b) ^ y.2.2.2 : Sˣ) := by
  have one : ∀ i (a : ℤ), ∏ j, u j ^ (Pi.single i a : Bool × Bool → ℤ) j = u i ^ a := fun i a => by
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero]) (by simp),
        Pi.single_eq_same]
  rcases μ with _ | μ
  · rw [show y.1 = 0 from h, zero_mul]
    exact mul_zero _
  · simp only [Option.elim, w864373, h.2, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, one,
        ← mul_assoc, h.1]

theorem w328053 {Φ η : Type} [Fintype η] (v : Φ → S) (u : η → Sˣ) (μ : Option (Φ × (η → ℤ))) :
    f (μ.elim 0 (w864373 v u)) = μ.elim 0
        (w864373 (f ∘ v) fun j => Units.map (f : S →* S') (u j)) := by
  rcases μ with _ | μ
  · exact map_zero f
  · simp only [Option.elim, w864373, map_mul, ← map_zpow, ← map_prod, Units.coe_map,
        MonoidHom.coe_coe, Function.comp]

theorem telescope : ∀ {r : ℕ} (P : Fin (r + 1) → S) (π : Fin r → S),
    (∀ j, P j.castSucc * π j = P j.succ) → P 0 * ∏ j, π j = P (Fin.last r)
  | 0, P, _, _ => by simp
  | r + 1, P, π, h => by
    rw [Fin.prod_univ_castSucc, ← mul_assoc, show P 0 = (P ∘ Fin.castSucc) 0 from rfl,
      telescope (P ∘ Fin.castSucc) (fun j => π j.castSucc) fun j => h j.castSucc]
    exact h (Fin.last r)
end w062003

theorem w768716 (hS : w494645.w923000) {p : ℕ} [Fact p.Prime] {K ζ : Type} [Field K]
    [CharP K p]
    {n : ℕ} {k : ℝ} (a : ζ → ℤ)
    {R : v129527 K fun _ : ζ => n} (hR : R ∈ w271546 p _ K 1 k) : ∃ R' ∈ w271546 p (fun _ : ζ => n) K 1 k,
      ∀ (S : Type) [CommRing S] [Algebra K S] (z : w300491 p ζ S), ev K _ z R' =
          ev K _ (fun i => (a i : WittVector p S) * z i) R := by
  obtain ⟨-, -, -, gen, int, -, mul, sub⟩ := hS p K n ζ _ (w317477 p (fun _ : ζ => n) K)
  obtain ⟨R', h₁, h₂⟩ := sub ζ (fun i => (a i : WittVector p _) * w317477 p (fun _ : ζ => n) K i) 1 k
    (fun i => mul 0 1 _ _ (by simpa using int (a i)) (by simpa using gen i)) ⟨R, hR, rfl⟩
  refine ⟨R', by simpa using h₁, fun S _ _ z => ?_⟩
  rw [show R' = ev K _ (fun i => (a i : WittVector p _) * w317477 p (fun _ : ζ => n) K i) R from
      (w323136 R').symm.trans h₂, w968919]
  refine congrArg (aeval · R) (funext fun v => ?_)
  have e : WittVector.truncate n (WittVector.map
      (ev K (fun _ : ζ => n) z : (v129527 K fun _ : ζ => n) →+* S) (w317477 p (fun _ : ζ => n) K v.1.1)) =
      WittVector.truncate n (z v.1.1) := TruncatedWittVector.ext fun j => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, w317477,
        WittVector.coeff_mk, dif_pos j.2]
    exact aeval_X _ _
  refine (WittVector.coeff_truncate _ ⟨_, v.2⟩).symm.trans
      (Eq.trans ?_ (WittVector.coeff_truncate _ ⟨_, v.2⟩))
  rw [w300491.map, map_mul, map_intCast, map_mul, map_mul, e]

section w647378
variable {σ L : Type} [Fintype σ] [DecidableEq σ] [Field L] {s s' r r' : ℕ}

omit [DecidableEq σ] in
theorem w454819 {γ : Type} {c : γ → L} {x w : σ ⊕ Fin r → L}
    {ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ}
    (w513829 : IsUnit (eval x (v882934
             fun i => w408800.v126221.subst c (ρ i)))) (h₀ : ∀ i, w (.inl i) = 0)
    (h : ∀ i, ∑ l, w002467 c x (pderiv (.inr l) (ρ i)) * w l = 0) : w = 0 := by
  have := Matrix.eq_zero_of_mulVec_eq_zero
      ((w355055 (RingHom.id L) c x ρ).symm.trans_ne w513829.ne_zero)
    (v := fun j => w (.inr j))
    (funext fun i => by simpa [Fintype.sum_sum_type, h₀, Matrix.mulVec, dotProduct] using h i)
  exact funext fun l => l.rec h₀ (congrFun this)

theorem w079297 {A : σ → Fin s' → L} {ν : σ → Fin r' → L} {span : σ → Fin s' ⊕ Fin r'}
    (h : IsUnit (Matrix.of fun i j => Sum.elim (A i) (ν i) (span j)).det) (y : σ → L) :
    ∃ (b : Fin s' → L) (b' : Fin r' → L), ∀ i, y i = ∑ k, A i k * b k + ∑ a, ν i a * b' a := by
  classical
  obtain ⟨d, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h) y
  refine ⟨fun k => ∑ j with span j = .inl k, d j, fun a => ∑ j with span j = .inr a, d j,
      fun i => ?_⟩
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_fiberwise _ span, Fintype.sum_sum_type]
  simp only [Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun j hj => ?_ <;>
    rw [Matrix.of_apply, (Finset.mem_filter.1 hj).2] <;> rfl

omit [Fintype σ] in
theorem v257502 (κ : w289150 σ s s' r) (z : w636955 (σ ⊕ Fin r) s s' r' L) {W : ℕ}
    (hκ : κ.v703907 z W) (u lam : Lˣ)
    (E : v696134 (σ ⊕ Fin r) r' r → L) {e₀ : L} (he : e₀ = if κ.kind = 1 then (κ.e κ.i₀ : L) else 1)
    (he₀ : e₀ ≠ 0)
    (hE : ∀ i, (κ.v493246 z i).2.1 * E i =
        (κ.v493246 z i).1 * (u ^ (κ.v493246 z i).2.2.1 * lam ^ (κ.v493246 z i).2.2.2 : Lˣ))
    (hV : ∀ a, ∃ (b : Fin s' → L) (b' : Fin r' → L), ∀ l, z.V l a = ∑ k, z.A l k * b k + ∑ a,
        z.ν l a * b' a) :
    v976633 z.A z.ν (fun l a => (E (.inl (.inr (some l, a))) + κ.e l * E
        (.inl (.inr (none, a))) / u) / e₀)
      fun o => o.elim 1 (fun _ => if κ.real then 2 ^ (s + r) else 1) * E (.inr o) := by
  have u0 := u.ne_zero
  refine ⟨fun a => ?_, fun j => ?_⟩
  · let M : Matrix (σ ⊕ Fin r) (Fin (s' + 1)) L :=
        Matrix.of fun l' => Fin.snoc (α := fun _ => L) (z.A l') (z.ν l' a)
    have base : lead M (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B κ.i₀) (Fin.last s').castSucc =
        κ.v929462 z :=
      congrArg Matrix.det (Matrix.ext fun i k : Fin s' => by
        change M (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B κ.i₀ i.castSucc) k.castSucc = _
        simp [M])
    obtain ⟨c, c₁, c₂, c₃⟩ := w420624 M _ _ (base ▸ hκ.2.1.ne_zero)
    refine ⟨fun k => lam * c k.castSucc, fun l => ?_⟩
    have h₁ := hE (.inl (.inr (some l, .inl a)))
    have h₂ := hE (.inl (.inr (none, .inl a)))
    have h₃ := hE (.inr none)
    have h₄ := w414413 M _ _ c₁ c₂ c₃ l
    rw [v015178, Fin.update_snoc_last, base, Fin.sum_univ_castSucc, c₁] at h₄
    simp only [w289150.v493246, ← he, zpow_zero, zpow_one, one_mul, zero_mul] at h₁ h₂ h₃
    simp only [M, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last] at h₄
    simp only [h₂, h₃, Option.elim, one_mul, mul_zero, zero_div, add_zero,
        mul_left_comm _ (lam : L), ← Finset.mul_sum]
    rw [div_eq_iff he₀]
    refine mul_left_cancel₀ hκ.2.1.ne_zero (h₁.trans ?_)
    erw [h₄]
    ring
  · obtain ⟨c, c₁, c₂, c₃⟩ := w420624 (κ.w382262 z) κ.τ (j.natAdd s) (hκ.2.2 _).ne_zero
    have hm := w414413 (κ.w382262 z) κ.τ _ c₁ c₂ c₃
    choose b b' hb using hV
    obtain ⟨C, hC⟩ : ∃ C : σ ⊕ Fin r → L, ∀ l, C l =
      ∑ k, Fin.append (z.V l) (fun j => if l = .inr j then (1 : L) else 0) k * c k :=
          ⟨_, fun _ => rfl⟩
    have hF : ∀ l, ∑ k, κ.w382262 z l k * c k = if κ.kind = 1 ∧
        l ≠ κ.i₀ then κ.e κ.i₀ * C l - κ.e l * C κ.i₀ else C l := by
      intro l
      simp only [w289150.w382262, hC]
      split_ifs
      · simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      · rfl
    refine ⟨fun k => ∑ a, b a k * c (a.castAdd r), fun k => ∑ a, b' a k * c (a.castAdd r), fun i =>
      c (i.natAdd s), c₁, fun i hi => c₂ _ (by simpa using hi), fun l => Eq.trans (b := C l) ?_ ?_⟩
    · have h₁ := hE (.inl (.inr (some l, .inr j)))
      have h₂ := hE (.inl (.inr (none, .inr j)))
      have h₃ := hE (.inr (some j))
      have p₀ := (hκ.2.2 (j.natAdd s).castSucc).ne_zero
      have p₁ := (hκ.2.2 (j.natAdd s).succ).ne_zero
      have w570589 : κ.w049674 (s + j) = 0 ∨ C κ.i₀ = 0 := by
        rw [w289150.w049674]
        split_ifs with h
        · have := c₃ _ h.2
          rw [Equiv.apply_symm_apply, hF, if_neg fun h => h.2 rfl] at this
          exact .inr this
        · exact .inl rfl
      simp only [w289150.v493246, hm, hF, zpow_zero, mul_one, Units.val_zpow_eq_zpow_val, zpow_sub₀ u0,
        zpow_one, ne_eq, not_true, and_false, if_false] at h₁ h₂ h₃
      simp only [Option.elim]
      rw [mul_right_comm] at h₃
      change lead (κ.w382262 z) κ.τ _ ≠ 0 at p₀
      have a₀ := zpow_ne_zero (κ.w049674 (s + j)) u0
      have a₁ := zpow_ne_zero (κ.w049674 (s + j + 1)) u0
      rw [eq_div_of_mul_eq p₀ h₃, eq_div_of_mul_eq p₁ ((mul_comm _ _).trans h₁),
          eq_div_of_mul_eq p₁ ((mul_comm _ _).trans h₂)]
      by_cases hk : κ.kind = 1
      · rw [if_pos hk] at he
        subst he
        by_cases hl : l = κ.i₀ <;> rcases w570589 with h | h <;>
          simp only [hk, hl, h, true_and, if_true, if_false, not_false_eq_true, zpow_zero] <;>
              field_simp <;> ring
      · rw [if_neg hk] at he
        simp only [hk, he, false_and, if_false]
        field_simp
        ring
    · rw [hC, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, hb, add_mul, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm, Finset.sum_comm (γ := Fin s)]
      rcases l with l | l <;> simp
end w647378

end w403962.w820376.w552837
