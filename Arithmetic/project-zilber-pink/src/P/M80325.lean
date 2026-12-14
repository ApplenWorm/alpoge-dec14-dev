import P.M52457

set_option autoImplicit false
noncomputable section
namespace w581521.w030224.X
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.w243304 w581521.L w581521.w882884.w915899
open w933418 (v921748 w940399 Eqv v261831 w277309 v083616)

variable {D : w063846} {𝔱 : w508236 D.n} (ρ : w816339 D 𝔱) {p d M : ℕ} {v : v921748 p} {β δ η : w427199 D.n ℚ}
theorem w148149 (x : w295602 D.n ℂ) : ρ.ω.map Int.cast * ad D.L ℂ x = ad D.L ℂ x * ρ.ω.map Int.cast := by
  simp only [ad, Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have := congrArg (Int.castRingHom ℂ).mapMatrix (ρ.w481399.2.1 (Pi.single j 1))
  rw [map_mul, map_mul, show ad D.L ℤ (Pi.single j 1) = D.L.c j by ext; simp [ad, Pi.single_apply]] at this
  exact this
theorem w017158 {A : w427199 D.n ℂ} {x : w295602 D.n ℂ} {l : ℂ} (h : A *ᵥ x = l • x) (m : ℕ) : (A ^ m) *ᵥ x = l ^ m • x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
theorem all {ι : Type} (e : Module.Basis ι ℂ (w295602 D.n ℂ)) (A : w427199 D.n ℂ) (W : Submodule ℂ (w295602 D.n ℂ)) (h : ∀ j, A *ᵥ e j ∈ W) (z) :
    A *ᵥ z ∈ W := (Submodule.span_le (p := W.comap A.mulVecLin)).2 (Set.range_subset_iff.2 h) (e.mem_span z)
theorem w019707 (α : w427199 D.n ℚ) (x) : v337716 (w729349 (α *ᵥ x)) = v083616 α *ᵥ v337716 (w729349 x) := (congrArg v337716 (w506176 α x)).symm.trans (w124005 α _)
theorem w538792 (t : ℚ) (x : w427199 D.n ℚ) : v083616 (t • x) = (t : ℂ) • v083616 x := Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem w881442 {f : Fin 3 → ℂ} (h : f 1 = 1) (h' : f 0 * f 2 = 1) {a b} (n : a ≠ b) (e : f a = f b) (c) : f c ^ 2 = 1 := by
  have : f 0 = f 2 := by fin_cases a <;> fin_cases b <;> simp_all [eq_comm (a := (1 : ℂ))]
  fin_cases c <;> simp_all [pow_two]
theorem w496941 (hp : p.Prime) (c : d.Coprime p) (h : w940399 D D (d * p) β) : v327689 v.V.toSubring ((p : ℂ) • v083616 β) := by
  have := (w589679 h).smul (w244083 (v := v) hp c).2
  rwa [Nat.cast_mul, mul_smul, inv_smul_smul₀ (w244083 (v := v) hp c).1] at this
theorem w836235 (hk : w940399 D D d δ) (f : ∀ a ∈ 𝔱, δ *ᵥ a = a) : ∃ x : _ → ℂ, (∀ j, v083616 δ *ᵥ ρ.e j = x j • ρ.e j) ∧
    ∀ τ, x (τ, 1) = 1 ∧ x (τ, 0) * x (τ, 2) = 1 := by
  have o : ∀ τ, v083616 δ *ᵥ ρ.e (τ, 1) = ρ.e (τ, 1) := fun τ => (Submodule.span_le (p := LinearMap.eqLocus (v083616 δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (w019707 δ a).symm.trans (by rw [f a m]; rfl)) (ρ.tor τ)
  choose x hx using w509195.w257273 ρ.wt (w320326 hk) o
  refine ⟨x, hx, fun τ => ⟨smul_left_injective ℂ (ρ.e.ne_zero _) (((hx _).symm.trans (o τ)).trans (one_smul _ _).symm), ?_⟩⟩
  obtain ⟨⟨s, c⟩, n⟩ : ∃ b, ρ.e (τ, 0) ⬝ᵥ w825663 D.L ℂ *ᵥ ρ.e b ≠ 0 := by_contra fun z => ρ.e.ne_zero (τ, 0)
    (eq_zero_of_vecMul_eq_zero (w084195 D.mem) (dotProduct_eq_zero _ fun y => by
      rw [← dotProduct_mulVec, ← ρ.e.sum_repr y]; simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul,
        fun b => not_not.1 (not_exists.1 z b), smul_zero, Finset.sum_const_zero]))
  have k := w519622 (L := D.L) (ρ.e (τ, 1)) (ρ.e (τ, 0)) (ρ.e (s, c))
  rw [ρ.wt, ρ.wt, smul_dotProduct, mulVec_smul, dotProduct_smul, ← neg_smul] at k
  have k := mul_right_cancel₀ n k
  obtain ⟨rfl, rfl⟩ : τ = s ∧ c = 2 := by
    by_cases e : τ = s
    · refine ⟨e, Fin.ext (Nat.cast_injective (R := ℂ) ?_)⟩
      rw [ite_eq_left rfl, ite_eq_left e] at k
      simp only [Fin.val_zero, Nat.cast_zero, Fin.val_two, Nat.cast_ofNat] at k ⊢
      linear_combination -k
    · simp [e] at k
  have := congrArg (fun X => ρ.e (τ, 0) ⬝ᵥ X *ᵥ ρ.e (τ, 2)) ((w320326 hk).w825663 (w233892 hk))
  simp only [← mulVec_mulVec] at this
  rw [dotProduct_mulVec, vecMul_transpose, hx, hx, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul] at this
  exact mul_right_cancel₀ n (this.trans (one_mul _).symm)
theorem w320615 {σ} {x : _ → ℂ} (h : v261831 v 𝔱 M (ρ.e (σ, 1)) δ) (e : ∀ j, v083616 δ *ᵥ ρ.e j = x j • ρ.e j) (j) :
    v.V.valuation (x j) = v.V.valuation p ^ (if σ = j.1 then 1 - (j.2.1 : ℤ) else 0) :=
  h.2.2.2 _ _ _ (ρ.e.ne_zero j) ((ρ.wt σ j).trans (by split_ifs <;> simp)) (e j)
theorem w982252 {σ} {x : _ → ℂ} (h : v261831 v 𝔱 M (ρ.e (σ, 1)) δ) (e : ∀ j, v083616 δ *ᵥ ρ.e j = x j • ρ.e j) {N : ℕ} (o : 0 < N)
    {c : Fin 3} (n : c ≠ 1) : x (σ, c) ^ N ≠ 1 := fun z => by
  have := congrArg v.V.valuation z
  rw [map_pow, map_one, pow_eq_one_iff_of_nonneg zero_le o.ne', w320615 ρ h e, ite_eq_left rfl, zpow_eq_one_iff_right₀ zero_le v.lt.ne] at this
  exact n (Fin.ext (by simp only [Fin.val_one] at this ⊢; omega))
theorem w217843 (σ) : w189078 𝔱 (ρ.e (σ, 1)) := ⟨Submodule.span_mono (by rintro _ ⟨a, m, rfl⟩; exact ⟨_, w663332 m, rfl⟩) (ρ.tor σ), fun x l n e =>
  by_contra fun z => n (ρ.e.repr.injective (Finsupp.ext fun j => (w509195.w100299 ρ.e (ρ.wt σ) e fun q => z
    ⟨if σ = j.1 then 1 - (j.2.1 : ℤ) else 0, q.symm.trans (by split_ifs <;> simp)⟩).trans (by simp)))⟩
theorem w147532 (w109547 : D.v970510 ⊤ D.y₀) {ι : Type} (g : ι → w427199 D.n ℚ) (x : ι → _ → ℂ) (e : ∀ i j, v083616 (g i) *ᵥ ρ.e j = x i j • ρ.e j)
    (n : ∀ j, ∃ i, ∀ c, c ≠ 1 → x i (ρ.J j, c) ≠ 1) (τ) (h : ∀ i c, x i (τ, c) = 1) : False := by
  let Ω : w427199 D.n ℂ := ρ.ω.map Int.cast - ρ.a τ • 1
  have eΩ : ∀ j, Ω *ᵥ ρ.e j = (ρ.a j.1 - ρ.a τ) • ρ.e j := fun j => by
    rw [sub_mulVec, ρ.w481399.2.2, smul_mulVec, one_mulVec, sub_smul]
  have e' : ∀ i j, (v083616 (g i) - 1) *ᵥ ρ.e j = (x i j - 1) • ρ.e j := fun i j => by rw [sub_mulVec, e, one_mulVec, sub_smul, one_smul]
  let R := LinearMap.range Ω.mulVecLin
  let U : w508236 D.n := (R.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _)
  have c : ∀ y : w295602 D.n ℚ, v337716 (w729349 y) = Rat.castHom ℂ ∘ y := fun y => funext fun _ => Complex.ofReal_ratCast _
  have u : ∀ y, y ∈ U ↔ v337716 (w729349 y) ∈ R := fun y => c y ▸ Iff.rfl
  have b : ∀ j, Pi.basisFun ℂ _ j = v337716 (w729349 (Pi.single j 1 : w295602 D.n ℚ)) := fun j => funext fun a => by
    simp [c, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
  have s : ∀ i z, (v083616 (g i) - 1) *ᵥ z ∈ v015092 U := fun i => all (Pi.basisFun ℂ _) _ _ fun j => by
    have q : v083616 (g i - 1) = v083616 (g i) - 1 := (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans (congrArg _ w501138)
    rw [b, ← q, ← w019707]
    refine Submodule.subset_span ⟨_, (u _).2 ?_, rfl⟩
    rw [w019707, q]
    refine all ρ.e _ _ (fun ⟨σ, a⟩ => ?_) _
    rw [e']
    by_cases o : σ = τ
    · rw [o, h, sub_self, zero_smul]; exact zero_mem _
    · exact R.smul_mem _ ((R.smul_mem_iff (sub_ne_zero.2 (ρ.w481399.1.ne o))).1 ⟨_, eΩ (σ, a)⟩)
  have t := w109547.2 U (fun y _ y' m => (u _).2 (by
    obtain ⟨z, f⟩ := (u _).1 m
    refine ⟨ad D.L ℂ (v337716 (w729349 y)) *ᵥ z, ?_⟩
    rw [w019707, ← f, show v083616 (ad D.L ℚ y) = _ from w600122 (Rat.castHom ℂ) y, ← c, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      mulVec_mulVec, sub_mul, mul_sub, w148149, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])) (by
    rintro _ ⟨-, z, rfl⟩
    have := all ρ.e (ad D.L ℂ (Complex.I • v337716 D.y₀)) (v015092 U) (fun ⟨σ, a⟩ => by
      rw [ρ.w088828, w963047, sum_mulVec]
      refine sum_mem fun j _ => ?_
      rw [ρ.wt]
      split_ifs with o
      · obtain ⟨i, n⟩ := n j
        obtain rfl : ρ.J j = σ := o
        by_cases q : a = 1
        · simp [q]
        · exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ (sub_ne_zero.2 (n a q))).1 (e' i _ ▸ s i _))
      · simp) (v337716 z)
    rw [w758509, smul_mulVec, Submodule.smul_mem_iff _ Complex.I_ne_zero, w108612, ← w801708] at this
    exact w990276.2 fun φ => w101330.1 this (φ ∘ₗ Complex.reLm.restrictScalars ℚ))
  obtain ⟨z, f⟩ := all (Pi.basisFun ℂ _) 1 R (fun j => by rw [one_mulVec, b]; exact (u _).1 (t trivial)) (ρ.e (τ, 0))
  simpa [show Ω *ᵥ z = _ from f] using w509195.w648953 ρ.e eΩ z (τ, 0)
theorem w609929 {S : Set (w427199 D.n ℚ)} (sp : ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ S) {A : w427199 D.n ℂ} {h : w295602 D.n ℂ}
    (f : ∀ s ∈ S, A *ᵥ v083616 s *ᵥ h = v083616 s *ᵥ h) (x : w295602 D.n ℂ) : A *ᵥ ad D.L ℂ x *ᵥ h = ad D.L ℂ x *ᵥ h := by
  have k : ∀ s ∈ Submodule.span ℚ S, A *ᵥ v083616 s *ᵥ h = v083616 s *ᵥ h := fun s m => by
    induction m using Submodule.span_induction with
    | mem x m => exact f x m
    | zero => simp
    | add x y _ _ a b => rw [show v083616 (x + y) = v083616 x + v083616 y from map_add (Rat.castHom ℂ).mapMatrix x y, add_mulVec, mulVec_add, a, b]
    | smul t x _ a => rw [w538792, smul_mulVec, mulVec_smul, a]
  simp only [ad, sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [← w555943, show w277309 (D.L.c j) = ad D.L ℚ (Pi.single j 1) by simp [ad, Pi.single_apply]]
  exact k _ (sp _)
theorem v036057 (hp : p.Prime) (c : M.Coprime p) {r : ℕ} (hr : r.Prime) (b : w940399 D D p β) (h : w851664 D r M η)
    (m : v327689 v.V.toSubring (v083616 (β * η * β⁻¹))) : w851664 D r M (β * η * β⁻¹) := by
  obtain ⟨⟨j, h⟩, k, A, e⟩ := h
  obtain ⟨-, w747348, -, -, ⟨B, w583709⟩, B', w462446⟩ := w991203.1 b
  obtain ⟨M0, Mi⟩ := w244083 (v := v) hp c
  have w064955 : (M : ℚ) ≠ 0 := by exact_mod_cast M0
  obtain ⟨Z, z⟩ := w110703 (v := v) hp (α := (M : ℚ)⁻¹ • (r : ℚ) ^ k • (β * η * β⁻¹ - 1)) (fun x y => by
    simpa [one_apply, apply_ite (Rat.cast : ℚ → ℂ)] using ((m.v121055 .v122109).smul (pow_mem (natCast_mem _ r) k)).smul Mi x y) 2 ⟨B * A * B', by
      rw [w418333, w418333, w583709, w462446, (eq_inv_smul_iff₀ w064955).2 e.symm]
      simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_one, w747348]
      module⟩
  have q : Eqv r M (β * η * β⁻¹) 1 := ⟨k, Z, by rw [z, smul_inv_smul₀ w064955]⟩
  obtain ⟨_, _, a⟩ := w682046 (w086039 ▸ q : Eqv r M _ (w277309 1))
  exact ⟨w285142 hr (w138600 (w138600 b h) (w991288 b)) a, q⟩
def w949582 (v : v921748 p) (σ : Fin ρ.r) (β : w427199 D.n ℚ) : Prop := (∃ d : ℕ, d.Coprime p ∧ w940399 D D (d * p) β) ∧
  v327689 v.V.toSubring ((ρ.ω.map Int.cast - ρ.a σ • 1) * v083616 β) ∧ ¬ v327689 v.V.toSubring (v083616 β)
variable (k : (w825663 D.L ℂ).det⁻¹ ∈ v.V)
include k
theorem w786746 (h : w940399 D D d β) (m : v327689 v.V.toSubring (v083616 β)) : v327689 v.V.toSubring (v083616 β⁻¹) :=
  w484959 k (w090977 h ▸ v327689.mul (fun i j => m j i) w310585)
theorem w340727 (h : w940399 D D d β) (m : ∀ i, v327689 v.V.toSubring (v083616 β⁻¹ * v083616 (ad D.L ℚ (Pi.single i 1)) * v083616 β)) : v327689 v.V.toSubring (v083616 β) := by
  refine w657196 h ▸ w786746 k (w991288 h) (w484959 k fun i j => ?_)
  have e := m j
  rw [show v083616 (ad D.L ℚ _) = _ from w600122 (Rat.castHom ℂ) _, ← (w320326 (w991288 h)).w819044 (w625542 h),
    show Rat.castHom ℂ ∘ Pi.single j 1 = Pi.single j 1 from funext fun a => by simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]] at e
  rw [show (w825663 D.L ℂ * v083616 β⁻¹) i j = Pi.single i 1 ⬝ᵥ w825663 D.L ℂ *ᵥ v083616 β⁻¹ *ᵥ Pi.single j 1 by simp [mul_apply, mulVec, dotProduct, Pi.single_apply], w891079]
  refine sum_mem fun y _ => (v327689.ad fun z => ?_).mul e y y
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
open IsLocalRing in
theorem w361913 (w292208 : w558234) (w915672 : w815129) {E E' : w427199 D.n ℂ} {t : Fin D.n ≃ Fin ρ.r × Fin 3} (i : E' * E = 1)
    (w191678 : ρ.ω.map Int.cast = E * diagonal ((fun j => ρ.a j.1) ∘ t) * E') (a : v327689 v.V.toSubring E) (a' : v327689 v.V.toSubring E')
    (u : ∀ σ τ, (ρ.a σ - ρ.a τ)⁻¹ ∈ v.V) (hp : p.Prime) (p2 : p ≠ 2) (σ) : ∃ (S : Finset (w295602 D.n (ZMod p))) (w688233 : w427199 D.n ℚ → _ → Prop),
      S.card ≤ p + 1 ∧ (∀ β, w949582 ρ v σ β → ∃ s ∈ S, w688233 β s) ∧ ∀ β β' s, w688233 β s → w688233 β' s → v327689 v.V.toSubring (v083616 (β⁻¹ * β')) := by
  classical
  have am : ∀ σ, ρ.a σ ∈ v.V := fun σ => by
    have : ρ.a (t (t.symm (σ, 0))).1 ∈ _ := (w833227 i a a').1 (w191678 ▸ w555943 ρ.ω ▸ w446092 ρ.ω) _
    rwa [t.apply_symm_apply] at this
  have l := v.lt
  have nu : ∀ {x : ℂ}, x ≠ 0 → x⁻¹ ∈ v.V → ¬ v.V.valuation x < 1 := fun n m h => by simpa [n] using w942729 m h
  have := Fact.mk hp
  have := w532367 (v := v) hp
  let ι := ZMod.castHom (dvd_refl p) (ResidueField v.V)
  let a₀ := fun τ => (⟨_, am τ⟩ : v.V)
  let E₀ : w427199 D.n v.V := of fun x y => ⟨_, a x y⟩
  let E₁ : w427199 D.n v.V := of fun x y => ⟨_, a' x y⟩
  have inj := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := v.V.subtype) Subtype.val_injective
  have i₀ : E₁ * E₀ = 1 := inj (Matrix.map_mul.trans (i.trans (Matrix.map_one _ rfl rfl).symm))
  have e₀ : ρ.ω.map Int.cast = E₀ * diagonal (fun j => a₀ (t j).1) * E₁ := inj (w191678.trans (by
    simp only [Matrix.map_mul, diagonal_map (map_zero _)]; rfl))
  have w451517 : ∀ (R : Type) [CommRing R], (w825663 D.L R).det = (w825663 D.L ℤ).det := fun R _ => (Int.cast_det _).symm
  obtain ⟨W, w247127, w187560, w850106⟩ := w504400 ι (ω := ρ.ω.map Int.cast) (E := E₀.map (residue _)) (E' := E₁.map (residue _))
    (a := fun j => residue _ (a₀ (t j).1)) (residue _ (a₀ σ)) (by rw [← Matrix.map_mul, i₀, Matrix.map_one _ (map_zero _) (map_one _)])
    (by rw [← diagonal_map (map_zero _), ← Matrix.map_mul, ← Matrix.map_mul, ← e₀]; ext; simp)
    ((Fintype.card_le_of_injective (fun j => (t j.1).2) fun x y e => by
      have s : ∀ x : {j // residue _ (a₀ (t j).1) = residue _ (a₀ σ)}, (t x.1).1 = σ := fun x => by_contra fun n =>
        nu (sub_ne_zero.2 (ρ.w481399.1.ne n)) (u _ _) ((w620971 (a₀ _ - a₀ σ)).1 (by rw [map_sub, x.2, sub_self]))
      exact Subtype.ext (t.injective (Prod.ext ((s x).trans (s y).symm) e))).trans_eq (Fintype.card_fin 3))
    (w661033 ρ _) (fun z => nu (w084195 D.mem) k (by
      obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((w451517 _).symm.trans z)
      rw [w451517, e, Int.cast_mul, Int.cast_natCast]; exact w942729 (intCast_mem _ m) l))
  obtain ⟨ln, S, s1, s2⟩ := w915672 _ p _ W p2 w804354 w247127 w187560
  have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have w433707 : ∀ {B B' : w427199 D.n ℤ} {β β'} {d d' : ℕ}, w277309 B = ((d * p : ℕ) : ℚ) • β → w277309 B' = ((d' * p : ℕ) : ℚ) • β' →
      w277309 (Bᵀ * w825663 D.L ℤ * B') = (p ^ 2 : ℚ) • ((d * d' : ℕ) : ℚ) • (βᵀ * w825663 D.L ℚ * β') := fun {B B' β β' d d'} e e' => by
    rw [w418333, w418333, show w277309 Bᵀ = (w277309 B)ᵀ from rfl, e, e', transpose_smul, smul_mul_assoc, smul_mul_smul_comm, smul_smul]
    exact congrArg₂ _ (by push_cast; ring) rfl
  refine ⟨S, fun β s => ∃ d : ℕ, d.Coprime p ∧ w940399 D D (d * p) β ∧ ∃ B, w277309 B = ((d * p : ℕ) : ℚ) • β ∧ w217210 (p ^ 2) (Bᵀ * w825663 D.L ℤ * B) 0 ∧
    ∃ u : w295602 D.n (ZMod p), u ≠ 0 ∧ B.map Int.cast = vecMulVec s u, s1, fun β ⟨⟨d, co, b⟩, e, n⟩ => ?_, ?_⟩
  · obtain ⟨-, w747348, w583709, -, ⟨B, eB⟩, -⟩ := w991203.1 b
    have o : Bᵀ * w825663 D.L ℤ * B = (p : ℤ) ^ 2 • (d * d : ℤ) • w825663 D.L ℤ := w096662 (by
      rw [w433707 eB eB, L.w954675.w825663 w583709.1 w747348, w693582, w693582]; push_cast; rfl)
    let x := fun j i => (B i j : ZMod p)
    have x0 : ∀ j j', x j ⬝ᵥ w825663 D.L (ZMod p) *ᵥ x j' = 0 := fun j j' => by
      simpa [mul_apply, mulVec, dotProduct, w825663, x, -zsmul_eq_mul] using
        congrArg (Int.cast : ℤ → ZMod p) (congrFun₂ ((mul_assoc Bᵀ _ B).symm.trans o :) j j')
    have w164545 : B.map Int.cast = (p : ℂ) • (d : ℂ) • v083616 β := (w555943 B).symm.trans (eB ▸ Matrix.ext fun _ _ => by simp [mul_assoc, mul_left_comm])
    have w482496 : ∀ j, x j ∈ W := fun j => w850106 _ (funext fun y => by
      have := (w620971 ((((ρ.ω * B) y j : ℤ) : v.V) - a₀ σ * ((B y j : ℤ) : v.V))).2 (Eq.trans_lt (congrArg _ (by
        have : (ρ.ω.map Int.cast * B.map Int.cast - ρ.a σ • B.map Int.cast : w427199 D.n ℂ) =
            (p : ℂ) • (d : ℂ) • ((ρ.ω.map Int.cast - ρ.a σ • 1) * v083616 β : w427199 D.n ℂ) := by
          rw [← mul_smul_comm, ← mul_smul_comm, ← w164545, sub_mul, smul_mul_assoc, one_mul]
        simpa [mul_apply, a₀] using congrFun₂ this y j)) (w942729 (e.smul (natCast_mem _ d) y j) l))
      simpa [mul_apply, mulVec, dotProduct, x, sub_eq_zero] using this)
    obtain ⟨j, x1⟩ : ∃ j, x j ≠ 0 := by_contra fun z => n fun y j => by
      obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (not_not.1 (not_exists.1 z j)) y)
      have := mul_mem (w244083 (v := v) hp co).2 (intCast_mem _ m)
      rwa [mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (show (p : ℂ) * m = p * (d * v083616 β y j) by simpa [e] using congrFun₂ w164545 y j),
        inv_mul_cancel_left₀ (w244083 (v := v) hp co).1] at this
    obtain ⟨s, m, c, e⟩ := s2 _ (w482496 j) (x0 j j) x1
    choose c' e' using fun j' => ln _ (w482496 j) _ (w482496 j') x1 (x0 j j) (x0 j j') (x0 j' j')
    have z : ∀ j' y, x j' y = s y * (c' j' * c) := fun j' y => by rw [e' j', e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    exact ⟨s, m, d, co, b, B, eB, fun y y' => ⟨d * d * w825663 D.L ℤ y y', by simp [o, -zsmul_eq_mul]⟩, fun j => c' j * c,
      fun q => x1 (funext fun y => by rw [z, show c' j * c = 0 from congrFun q j, mul_zero]; rfl), Matrix.ext fun y j' => z j' y⟩
  rintro β β' s ⟨d, co, h, B, e, b⟩ ⟨d', w803227, -, B', e', b'⟩
  choose Z z using w292208 _ p _ B B' s hp p2 w804354 (by rintro _ (rfl | rfl); exacts [b, b'])
  have o : w277309 (of Z) = ((d * d' : ℕ) : ℚ) • (βᵀ * w825663 D.L ℚ * β') := Matrix.ext fun x y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by
    simpa using (congrArg (Int.cast : ℤ → ℚ) ((z x y).symm.trans (sub_zero _))).trans (congrFun₂ (w433707 e e') x y))
  refine w484959 k ?_
  obtain ⟨d0, d1⟩ := w244083 (v := v) hp (co.mul_left w803227)
  have := (w446092 (S := v.V.toSubring) (of Z)).smul d1
  rwa [o, w538792, Rat.cast_natCast, inv_smul_smul₀ d0, w728465, w728465, show v083616 (w825663 D.L ℚ) = w825663 D.L ℂ from Matrix.ext fun _ _ => Rat.cast_intCast _,
    show v083616 βᵀ = (v083616 β)ᵀ from rfl, ← w090977 h, mul_assoc, ← w728465] at this

end w581521.w030224.X
