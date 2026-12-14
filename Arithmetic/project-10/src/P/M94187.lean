module
public import P.M78054

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w249689.w271247
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.Core w439130.w966260.v542217 w047437

variable {α β σ φ : Type} {κ : ℕ}

def w570199 (β σ : Type) (κ : ℕ) (a : α) : w620892 α β σ κ := .inl (.inl a)
def w482155 (j : Fin 3) : w620892 α β σ κ := .inr (.inl j)
def v594492 (b : w331980 σ κ) : w620892 α β σ κ := .inr (.inr (.inl b))
def w731930 (b i : w331980 σ κ) : w620892 α β σ κ := .inr (.inr (.inr (.inl (b, i))))
def v685860 (b i : w331980 σ κ) : w620892 α β σ κ := .inr (.inr (.inr (.inr (b, i))))

def v919740 (κ : ℕ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α) (E : ℕ) :
    w287700 β σ κ → MvPolynomial (w620892 α β σ κ) ℤ
  | .inl w => rename (w570199 β σ κ) den * X (.inl (.inr w)) - rename (w570199 β σ κ) (num w)
  | .inr (.inl j) => if j = 0 then X (w482155 0) - rename (w570199 β σ κ) den else X (w482155 2) - (1 + X (w482155 1) * X (w482155 0) ^ E)
  | .inr (.inr (b, i)) => X (v685860 b i) - (X (v594492 b) * rename (w570199 β σ κ ∘ e) (monomial i.1 1) + X (w482155 2) * X (w731930 b i))

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def w899055 (p : ℕ) [Fact p.Prime] (n : ℕ) (ι : Type) : MvPolynomial ι ℤ →+* w007973 (w080701.w702044 p) n ι :=
  (w199037 p (fun _ : ι => n) (w080701.w702044 p)).toRingHom.comp (MvPolynomial.map (Int.castRingHom _))

theorem w251281 {ι : Type} (F : MvPolynomial ι ℤ) :
    w899055 p n ι F = w199037 p (fun _ : ι => n) (w080701.w702044 p) (MvPolynomial.map (Int.castRingHom _) F) := rfl

theorem w825415 {ι : Type} (l : ι) : w899055 p n ι (X l) = w516845 p (w080701.w702044 p) n l := by
  rw [w251281, map_X, w199037, aeval_X, w516845]

theorem w304447 {ι : Type} (F : MvPolynomial ι ℤ) : w899055 p n ι F = aeval (w516845 p (w080701.w702044 p) n) F := by
  have : w899055 p n ι = (aeval (w516845 p (w080701.w702044 p) n) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom :=
    ringHom_ext (fun r => by simp) fun l => by simp [w825415]
  exact DFunLike.congr_fun this F

theorem w460773 {ι : Type} {K : Type} [Field K] {ω : ι → ℝ} {x y : ℝ} (h : x ≤ y) :
    w271546 p (fun _ : ι => n) K ω x ≤ w271546 p (fun _ : ι => n) K ω y := fun _ hA => v824598 hA h

theorem w247765 {ι κ' : Type} {K : Type} [Field K] {k k' : ℕ} (h : k ≤ k') (r : w300491 p κ' (w007973 K n ι)) :
    w783971 p K n k r ≤ w783971 p K n k' r := Submodule.map_mono (inf_le_inf_left _ (w460773 (Nat.cast_le.2 h)))

theorem w025227 {ι : Type} {K : Type} [Field K] {τ : ι → ℝ} {t₀ c : ℝ} {A : w007973 K n ι} (h₀ : 0 ≤ t₀) (hτ : ∀ l, τ l ≤ t₀)
    (h : A ∈ w271546 p _ K 1 c) : A ∈ w271546 p _ K τ (t₀ * c) := by
  refine w606670.2 fun a ha => (w946431 hτ a).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (w606670.1 h a ha) h₀)
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem w859984 [Fintype (w331980 σ κ)] {K : Type} [CommRing K] {h : MvPolynomial σ K} (hh : h.IsHomogeneous κ) :
    h = ∑ i : w331980 σ κ, h.coeff i.1 • monomial i.1 (1 : K) := by
  classical
  ext a
  simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases ha : a.degree = κ
  · rw [Finset.sum_eq_single ⟨a, ha⟩ (fun i _ hi => if_neg fun e => hi (Subtype.ext e)) (by simp), if_pos rfl]
  · rw [hh.coeff_eq_zero ha]
    exact (Finset.sum_eq_zero fun i _ => if_neg fun e : i.1 = a => ha (e ▸ i.2)).symm

theorem w026510 {S : Type} [CommRing S] {x y : WittVector p S}
    (h : WittVector.truncate n x = WittVector.truncate n y) : w647678 n x y := fun j hj => by
  simpa only [WittVector.coeff_truncate] using congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h

theorem w230860 (hB : w164863) [Fintype α] [Fintype β] (hn : 0 < n) (den : MvPolynomial α ℤ) :
    w445050 p (w080701.w702044 p) n (β := β) (up p den) = w899055 p n _ (rename .inl den) := by
  rw [w251281, (hB p _ _ n hn).1, w445050, w714155, aeval_rename]
  rfl

theorem w992909 (hT : v483322) (h3 : w737394) (hB : w164863) [Fintype α] [Fintype β] [Fintype (w331980 σ κ)]
    (hn : 0 < n) {k a t E k' w730600 : ℕ} (hk : 0 < k) {den : MvPolynomial α ℤ} {num : β → MvPolynomial α ℤ} {e : σ → α}
    {u : φ → α} (hden : den.totalDegree ≤ k) {P : w007973 (w080701.w702044 p) n (α ⊕ β)}
    {𝒳 : Submodule (w080701.w702044 p) (w007973 (w080701.w702044 p) n (α ⊕ β))}
    (out : w808508 p (w080701.w702044 p) n (up p den) (fun l => up p (num l)) e u a t κ E k' P 𝒳)
    {τ : w620892 α β σ κ → ℝ} {γ₀ : ℝ} {γ : ℕ → ℝ} (hτ : ∀ l, 0 ≤ τ (.inl l) ∧ τ (.inl l) ≤ k) (w730233 : 0 ≤ γ₀)
    (hP : P ∈ w271546 p _ _ (τ ∘ .inl) γ₀) (w586492 : γ 0 = k * k') (g1 : γ 1 = a * γ₀ + k * t) (g2 : 0 ≤ γ 2)
    (hy : ∀ b i, τ (v685860 b i) ≤ γ 2) (w633647 : 2 * (k' + k * E + κ + 1) + 2 ≤ w730600) :
    ∃ h : MvPolynomial σ (w080701.w702044 p), h ≠ 0 ∧ h.IsHomogeneous κ ∧ ∀ b,
      ∑ i : w331980 σ κ, h.coeff i.1 • w899055 p n _ (X (v685860 b i)) ∈
        null p (w080701.w702044 p) n w730600 (fun i => aeval (w317477 p (fun _ => n) (w080701.w702044 p)) (v919740 κ den num e E i)) τ γ
          (w683356 (w899055 p n _ (X (w482155 2))) fun f => w899055 p n _ (X (w570199 β σ κ (u f))) ^ a) 3 := by
  obtain ⟨-, -, -, w345046, -⟩ := hT p (w080701.w702044 p) n
  obtain ⟨pd, -, -, pb, w153357⟩ := w345046 (Sum.inl : α ⊕ β → w620892 α β σ κ) Sum.inl_injective
  obtain ⟨w747348, w583709, w462446, -⟩ := hB p (w080701.w702044 p) (w620892 α β σ κ) n hn
  obtain ⟨h, h0, hh, htop⟩ := out.top
  set π := pull p (w080701.w702044 p) n (Sum.inl : α ⊕ β → w620892 α β σ κ) with hπ
  set r : w300491 p (w287700 β σ κ) (w007973 (w080701.w702044 p) n (w620892 α β σ κ)) :=
    fun i => aeval (w317477 p (fun _ => n) (w080701.w702044 p)) (v919740 κ den num e E i) with hr
  set w122443 := k' + k * E + κ + 1 with w602379
  have w219224 : (k' : ℝ) ≤ w122443 := Nat.cast_le.2 (by omega)
  have w629653 : ∀ i, w899055 p n _ (v919740 κ den num e E i) ∈ w783971 p _ n w122443 r := fun i => by
    rw [w251281, w747348]
    exact w583709 _ r w122443 i (by omega)
  have w565601 : ∀ F, π (w899055 p n _ F) = w899055 p n _ (rename .inl F) := fun F => by
    rw [w251281, pb, w251281, map_rename]
  have w676116 : π (w445050 p _ n (up p den)) = w899055 p n _ (rename (w570199 β σ κ) den) := by
    rw [w230860 hB hn, w565601, rename_rename]
    rfl
  have w151792 : ∀ l, π (w397321 p _ n l) = w899055 p n _ (X (w570199 β σ κ l)) := fun l => by
    have : w397321 p (w080701.w702044 p) n (β := β) l = w899055 p n _ (X (.inl l)) := (w825415 _).symm
    rw [this, w565601, rename_X]
    rfl
  have w830217 : ∀ {A}, A ∈ w271546 p _ _ 1 k' → π A ∈ w271546 p _ _ 1 w122443 := fun hA => v824598 (pd 1 _ _ hA) w219224
  have w719881 : (w783971 p _ n k' (rel p _ n (up p den) fun l => up p (num l))).map π.toLinearMap ≤ w783971 p _ n w122443 r := by
    refine (w153357 Sum.inl _ r k' Sum.inl_injective fun w => ?_).trans (w247765 (by omega) r)
    refine w026510 ?_
    have tr : ∀ l, WittVector.truncate n (WittVector.map π.toRingHom (w317477 p (fun _ => n) (w080701.w702044 p) l)) =
        WittVector.truncate n (w317477 p (fun _ => n) (w080701.w702044 p) (.inl l : w620892 α β σ κ)) := fun l =>
      w920867 (dep := fun _ => n) (fun s => w317477 p (fun _ => n) (w080701.w702044 p) (.inl s : w620892 α β σ κ)) l
    simp only [hr, rel, v919740, w714155, map_sub, map_mul, aeval_X, aeval_rename, w104209, tr]
    rfl
  have w312559 : ∀ {N : Submodule (w080701.w702044 p) _} {N' : Submodule (w080701.w702044 p) _} {A}, A ∈ N * w271546 p _ _ 1 k' → N.map π.toLinearMap ≤ N' → π A ∈ N' * w271546 p _ _ 1 w122443 := by
    intro N N' A hA hN
    have := Submodule.mem_map_of_mem (f := π.toLinearMap) hA
    rw [Submodule.map_mul] at this
    refine mul_le_mul' hN ?_ this
    rintro _ ⟨x, hx, rfl⟩
    exact w830217 hx
  have w978618 : ∀ l, w899055 p n (w620892 α β σ κ) (X l) ∈ w271546 p _ _ 1 1 := fun l => w825415 (p := p) (n := n) l ▸ w465393 hn l
  have w456038 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have w540254 : w899055 p n _ (rename (w570199 β σ κ) den) ∈ w271546 p _ _ 1 k := by
    rw [w304447]
    exact w101642 hn ((totalDegree_rename_le _ _).trans hden)
  have w640775 : π (w199037 p _ _ (rename (fun s => Sum.inl (e s)) h)) =
      ∑ i : w331980 σ κ, h.coeff i.1 • w899055 p n _ (rename (w570199 β σ κ ∘ e) (monomial i.1 1)) := by
    rw [pb, rename_rename]
    conv_lhs => rw [w859984 hh]
    simp only [map_sum, map_smul, w251281, map_rename, map_monomial, map_one]
    rfl
  refine ⟨h, h0, hh, fun b => h3 p _ _ _ φ n w122443 w730600 r τ γ _ (w899055 p n _ (X (w482155 1)))
    (w899055 p n _ (rename (w570199 β σ κ) den) ^ E) (π (w199037 p _ _ (rename (fun s => Sum.inl (e s)) h)))
    (w899055 p n _ (X (v594492 b))) (∑ i : w331980 σ κ, h.coeff i.1 • w899055 p n _ (X (w731930 b i))) _ _ (𝒳.map π.toLinearMap) w633647
    (by omega) ?_ (w978618 _) ?_ (w978618 _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have w575353 := w629653 (.inr (.inl 0))
    have r1 := w629653 (.inr (.inl 1))
    simp only [v919740, if_true, one_ne_zero, if_false, map_sub, map_add, map_one, map_mul, map_pow] at w575353 r1
    have w281695 := (Commute.all (w899055 p n (w620892 α β σ κ) (X (w482155 0))) (w899055 p n _ (rename (w570199 β σ κ) den))).geom_sum₂_mul E
    have hS : w899055 p n (w620892 α β σ κ) (X (w482155 1)) * ∑ i ∈ Finset.range E, w899055 p n _ (X (w482155 0)) ^ i *
        w899055 p n _ (rename (w570199 β σ κ) den) ^ (E - 1 - i) ∈ w271546 p _ _ 1 w122443 := by
      refine v824598 (w294710 (w978618 _) (Submodule.sum_mem _ fun i hi => v824598 (y := (k * E : ℕ))
        (w294710 (w539713 (v824598 (w978618 _) w456038) i) (w539713 w540254 _)) ?_)) (by exact_mod_cast (by omega : 1 + k * E ≤ w122443))
      have : i * k + (E - 1 - i) * k ≤ k * E := by
        rw [← add_mul, mul_comm]
        exact Nat.mul_le_mul_left k (by have := Finset.mem_range.1 hi; omega)
      exact_mod_cast this
    have one : (1 : w007973 (w080701.w702044 p) n (w620892 α β σ κ)) ∈ w271546 p _ _ 1 w122443 :=
      v824598 (by simpa using w539713 (w978618 (w482155 0)) 0) (Nat.cast_nonneg _)
    convert add_mem (Submodule.mul_mem_mul r1 one) (Submodule.mul_mem_mul w575353 hS) using 1
    linear_combination (-w899055 p n (w620892 α β σ κ) (X (w482155 1))) * w281695
  · exact v824598 (w539713 w540254 E) (by exact_mod_cast (by rw [mul_comm]; omega : E * k ≤ w122443))
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (w978618 _)
  · rw [w640775]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [w304447]
    refine w101642 hn ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_))
    have : i.1.sum (fun _ => id) = κ := i.2
    omega
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (w978618 _)
  · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have := w462446 (X (v685860 b i)) τ (γ 2) g2 fun l hl => by
      rw [vars_X, Finset.mem_singleton] at hl
      exact hl ▸ hy b i
    rw [w251281, map_X]
    simpa using this
  · exact Submodule.map_le_iff_le_comap.2 fun _ hx => w830217 (out.deg hx)
  · exact Submodule.map_le_iff_le_comap.2 fun _ hx => g1 ▸ pd τ _ _ (out.tau _ k γ₀ (Nat.cast_nonneg _) hτ w730233 hP hx)
  · rintro f _ ⟨x, hx, rfl⟩
    obtain ⟨B, hB1, w347809, w789047⟩ := out.loc f x hx
    have e1 : π.toLinearMap x - w899055 p n _ (X (w570199 β σ κ (u f))) ^ a * π B = π (x - w397321 p _ n (u f) ^ a * B) := by
      rw [map_sub, map_mul, map_pow, w151792]
      rfl
    have d1 := sub_mem (out.deg hx) w347809
    refine ⟨π B, w830217 hB1, e1 ▸ w830217 d1, e1 ▸ w586492 ▸ pd τ _ _ (w025227 (Nat.cast_nonneg _) (fun l => (hτ l).2) d1), ?_⟩
    rw [e1, ← w676116, ← map_pow, ← map_mul]
    exact w312559 w789047 w719881
  · rw [← w676116, ← map_pow, ← map_mul]
    exact w312559 htop ((Submodule.map_sup _ _ _).trans_le (sup_le_sup_left w719881 _))
  · rw [w640775, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ => ?_
    have := Submodule.smul_mem _ (h.coeff i.1) (w629653 (.inr (.inr (b, i))))
    simpa only [v919740, map_sub, map_add, map_mul, smul_sub, smul_add, mul_smul_comm] using this

end w439130.w966260.w249689.w271247
