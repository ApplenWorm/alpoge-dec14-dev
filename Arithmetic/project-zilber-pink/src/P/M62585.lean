import P.M04642

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial w949381
open w357961.w560388 (w689164)

namespace w747698

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem w406083 (ω₁ ω₂ : ι → ℝ) (a : v174850 dep) :
    v957260 p (fun l => ω₁ l + ω₂ l) a = v957260 p ω₁ a + v957260 p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [v957260]
  | add a b ha hb => rw [w763942, w763942, w763942, ha, hb]; ring
  | single v c => simp only [v957260, Finsupp.weight_single, nsmul_eq_mul]; ring

theorem w862867 [DecidableEq ι] {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : v174850 dep) :
    v957260 p (w502878 T) a = (Finsupp.weight (w544844 p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  have h := w965482 (p := p) hn T a
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  rw [h]; field_simp

omit [Fact p.Prime] in
theorem w942560 {S : Type} [CommRing S] [Algebra K S] (Φ : w548559.w560912 S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : v973332 dep → ℤ) (z : w300491 p ι S)
    (hz : ∀ v : v973332 dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : v174850 dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  w548559.w560912.v912193 Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem w372918 {σ : Type} (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (w548559.w178168 K fun v => -(w v : ℤ)).F 0 := w548559.w731466.2 fun a _ => by
  simp only [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonpos fun v _ => by simp; positivity
end gen

section weights
variable {σ : Type}

theorem w108030 (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← w548559.w891024]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

theorem w374564 (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← w548559.w891024]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
end weights

section subst
variable {p : ℕ} [Fact p.Prime] {S R σ : Type} [CommRing S] [CommRing R] {Φ : w548559.w560912 S} {m : ℕ}

theorem w904668 (hm : Monotone Φ.F) (f : R →+* WittVector p S) (hf : ∀ a, w548559.w265716 Φ 0 m (f a))
    {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, w548559.w265716 Φ γ m (u i))
    {P : MvPolynomial σ R} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) : w548559.w265716 Φ (e₀ * γ) m (eval₂ f u P) := by
  rw [eval₂_eq]
  refine w548559.w265716.v078602 fun a ha => ?_
  have w728137 : ∀ t : Finset σ, w548559.w265716 Φ (((∑ i ∈ t, a i : ℕ) : ℤ) * γ) m (∏ i ∈ t, u i ^ a i) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using w548559.w265716.v122109
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).v712382 (by push_cast; ring)
  refine ((hf _).mul (w728137 a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem w924625 (hm : Monotone Φ.F) (f : R →+* WittVector p S) (hf : ∀ a, w548559.w265716 Φ 0 m (f a))
    {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, w548559.w265716 Φ 0 m (c i))
    (hu : ∀ i, w548559.w265716 Φ γ m (u i - c i)) (P : MvPolynomial σ R) :
    w548559.w265716 Φ γ m (eval₂ f u P - eval₂ f c P) := by
  have hu0 : ∀ i, w548559.w265716 Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using w548559.w265716.v665726
  | add P Q hP hQ =>
    have e : eval₂ f u (P + Q) - eval₂ f c (P + Q) = (eval₂ f u P - eval₂ f c P) + (eval₂ f u Q - eval₂ f c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ f u (P * X i) - eval₂ f c (P * X i) =
        (eval₂ f u P - eval₂ f c P) * u i + eval₂ f c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    have w860387 : w548559.w265716 Φ 0 m (eval₂ f c P) := by
      simpa using w904668 hm f hf le_rfl hc (le_refl P.totalDegree)
    rw [e]
    exact ((hP.mul (hu0 i)).v712382 (add_zero γ)).add ((w860387.mul (hu i)).v712382 (zero_add γ))
end subst

section w462499
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

def w663352 (κ : Type) (n : ℕ) : Bool × κ → ℕ := fun _ => n

omit [Fintype ι] [Fintype κ] in
variable {p} in
theorem w718215 (hn : 0 < n) (l : w534253 ι κ Unit s) : w198376 ι κ Unit n s l ≤ n := by
  unfold w198376; split <;> omega

variable (s) in
def w217279 (ρ : κ → MvPolynomial ι (v608917 p)) : w300491 p (Bool × κ) (v129527 (w080701.w702044 p) (w198376 ι κ Unit n s)) :=
  fun w910061 =>
  if w910061.1 then eval₂ (WittVector.map C) (fun m => w317477 p (w198376 ι κ Unit n s) (w080701.w702044 p) (.inl m)) (ρ w910061.2) -
      w317477 p (w198376 ι κ Unit n s) (w080701.w702044 p) (.inr (.inl w910061.2))
  else w317477 p (w198376 ι κ Unit n s) (w080701.w702044 p) (.inr (.inl w910061.2))

theorem w008981 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    w548559.w265716 (w100584 p dep (w080701.w702044 p) n Finset.univ) 1 m (w317477 p dep (w080701.w702044 p) l) := by
  have h := w278581 (p := p) (K := w080701.w702044 p) (dep := dep) (n := n) Finset.univ l m
  simpa [hl] using h

theorem w505128 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (m : ℕ) (a : v608917 p) :
    w548559.w265716 (w100584 p dep (w080701.w702044 p) n Finset.univ) 0 m
      (WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) dep) a) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact w548559.w789809 _ _

theorem w251450 {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι (v608917 p)) (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (w910061 : Bool × κ) (m : ℕ) :
    w548559.w265716 (w100584 p (w198376 ι κ Unit n s) (w080701.w702044 p) n Finset.univ) (k : ℤ) m (w217279 s p ρ w910061) := by
  have hm : Monotone (w100584 p (w198376 ι κ Unit n s) (w080701.w702044 p) n Finset.univ).F := w548559.w957124 _
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hy := (w008981 (τ := w534253 ι κ Unit s) (dep := w198376 ι κ Unit n s) p (.inr (.inl w910061.2)) rfl m).mono hm hk'
  unfold w217279
  split_ifs
  · have hr := w904668 hm _ (w505128 p m) zero_le_one
      (fun l => w008981 (τ := w534253 ι κ Unit s) (dep := w198376 ι κ Unit n s) p (.inl l) rfl m) (hρ w910061.2)
    rw [sub_eq_add_neg]
    exact (hr.v712382 (by ring)).add hy.v480196
  · exact hy
end w462499

section split
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ) in
def w041750 : Finset (Bool × κ) := Finset.univ.filter fun w910061 => w910061.1 = false
variable (κ) in
def w233569 : Finset (Bool × κ) := Finset.univ.filter fun w910061 => w910061.1 = true

theorem w270364 {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : j < dep l) :
    (w317477 p dep (w080701.w702044 p) l).coeff j = X (⟨(l, j), hj⟩ : v973332 dep) := by
  simp only [w317477, WittVector.coeff_mk]; exact dite_eq_left hj

theorem w646983 {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : ¬ j < dep l) :
    (w317477 p dep (w080701.w702044 p) l).coeff j = 0 := by
  simp only [w317477, WittVector.coeff_mk]; exact dite_eq_right hj

theorem w864775 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    w548559.w265716 (w548559.w178168 (w080701.w702044 p) fun v : v973332 dep => -(w544844 p n Finset.univ v : ℤ)) (-1) m
      (w317477 p dep (w080701.w702044 p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [w270364 p l hj]
    have hw : -1 * (p : ℤ) ^ j = -(w544844 p n Finset.univ (⟨(l, j), hj⟩ : v973332 dep) : ℤ) := by
      simp [w544844, hl]
    rw [hw]; exact w548559.w901833 _ _
  · rw [w646983 p l hj]; exact zero_mem _

theorem w036001 (ρ : κ → MvPolynomial ι (v608917 p)) (v : v973332 (w663352 κ n)) :
    (w217279 s p ρ v.1.1).coeff v.1.2 ∈
      (w548559.w178168 (w080701.w702044 p) fun w : v973332 (w198376 ι κ Unit n s) =>
        -(w544844 p n (w708541 (ι := ι) (φ := Unit) (s := s) κ) w : ℤ)).F (-(w544844 p n (w041750 κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hj' : j < w198376 ι κ Unit n s (.inr (.inl c)) := hj
    have hc : (w217279 s p ρ (false, c)).coeff j = X (⟨(.inr (.inl c), j), hj'⟩ : v973332 (w198376 ι κ Unit n s)) :=
      w270364 p (dep := w198376 ι κ Unit n s) (.inr (.inl c)) hj'
    have h1 : (false, c) ∈ w041750 κ := by simp [w041750]
    have h2 : (.inr (.inl c) : w534253 ι κ Unit s) ∈ w708541 (ι := ι) (φ := Unit) (s := s) κ := by simp [w708541]
    have hw : (w544844 p n (w041750 κ) (⟨((false, c), j), hj⟩ : v973332 (w663352 κ n)) : ℤ) =
        w544844 p n (w708541 (ι := ι) (φ := Unit) (s := s) κ) (⟨(.inr (.inl c), j), hj'⟩ : v973332 (w198376 ι κ Unit n s)) := by
      simp only [w544844]; rw [ite_eq_left h1, ite_eq_left h2]; rfl
    rw [hc, hw]; exact w548559.w901833 _ _
  · have hw : (w544844 p n (w041750 κ) (⟨((true, c), j), hj⟩ : v973332 (w663352 κ n)) : ℤ) = 0 := by
      simp [w544844, w041750]
    rw [hw]; exact w372918 _ _

theorem w543727 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : w300491 p τ (w080701.w702044 p)) : Monotone (w039200 dep (w080701.w702044 p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (w548559.w957124 _ h (AddSubgroup.mem_comap.1 hP))

theorem w433221 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : w300491 p τ (w080701.w702044 p)) (P : v129527 (w080701.w702044 p) dep) : P ∈ (w039200 dep (w080701.w702044 p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (w372918 _ _)

theorem w979966 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : w300491 p τ (w080701.w702044 p)) (m : ℕ) (w : WittVector p (v129527 (w080701.w702044 p) dep)) :
    w548559.w265716 (w039200 dep (w080701.w702044 p) n T y) 0 m w := fun j _ => by
  rw [zero_mul]; exact w433221 p T y _

omit [Fintype κ] [DecidableEq κ] in
variable {p} in
theorem w203271 {k : ℕ} (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι)
    (v : w996845 ι s (w067630 ι n s k)) (l : w534253 ι κ Unit s) (hl : w198376 ι κ Unit n s l = n) :
    w197712 (s := s) (k := k) n z ρ pl v l = w704587 (s := s) (k := k) n z ρ pl v l := by
  simp only [w197712, w300491.v254319, hl, Nat.sub_self, Function.iterate_zero, id]

variable {p} in
theorem w489557 {k : ℕ} (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι)
    (i : Fin s) (g : ι → Fin (w067630 ι n s k + 1)) (v : v973332 (w663352 κ n)) :
    (w217279 s p ρ v.1.1).coeff v.1.2 ∈
      (w039200 (w198376 ι κ Unit n s) (w080701.w702044 p) n (w591434 (ι := ι) (φ := Unit) κ i)
        (w197712 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))))).F
        (-(w544844 p n (w233569 κ) v : ℤ)) := by
  set y := w197712 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) with hy
  have w438260 := w543727 p (n := n) (dep := w198376 ι κ Unit n s) (w591434 (ι := ι) (φ := Unit) κ i) y
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hw : (w544844 p n (w233569 κ) (⟨((false, c), j), hj⟩ : v973332 (w663352 κ n)) : ℤ) = 0 := by
      simp [w544844, w233569]
    rw [hw]; exact w433221 p _ _ _
  · have hn : 0 < n := by have : j < n := hj; omega
    have hU : ∀ l : w534253 ι κ Unit s, l ∈ w591434 (ι := ι) (φ := Unit) κ i → w198376 ι κ Unit n s l = n →
        w548559.w265716 (w039200 (w198376 ι κ Unit n s) (w080701.w702044 p) n (w591434 (ι := ι) (φ := Unit) κ i) y) (-1) (n - 1)
          (w317477 p (w198376 ι κ Unit n s) (w080701.w702044 p) l -
            w300491.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) (w198376 ι κ Unit n s)) y l) := fun l hl hd => by
      have h := w651624 (p := p) (K := w080701.w702044 p) (dep := w198376 ι κ Unit n s) (n := n)
        (w591434 (ι := ι) (φ := Unit) κ i) y l (m := n - 1) (by rw [hd]; omega)
      simpa [hl, hd] using h
    have h3 : eval₂ (WittVector.map C)
        (fun m => w300491.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) (w198376 ι κ Unit n s)) y (.inl m)) (ρ c) =
        w300491.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) (w198376 ι κ Unit n s)) y (.inr (.inl c)) := by
      simp only [w300491.map, hy, w203271 z ρ pl _ (.inl _) rfl,
        w203271 z ρ pl _ (.inr (.inl c)) rfl, w704587, MvPolynomial.eval, coe_eval₂Hom]
      rw [hom_eval₂, RingHom.comp_id]
    have hsub := w924625 w438260 (WittVector.map C) (fun _ => w979966 p _ y _ _) (by norm_num : (-1 : ℤ) ≤ 0)
      (c := fun m => w300491.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) (w198376 ι κ Unit n s)) y (.inl m))
      (u := fun m => w317477 p (w198376 ι κ Unit n s) (w080701.w702044 p) (.inl m))
      (fun m => w979966 p _ y _ _)
      (fun m => hU (.inl m) (by simp [w591434]) rfl) (ρ c)
    have hE : w548559.w265716 (w039200 (w198376 ι κ Unit n s) (w080701.w702044 p) n (w591434 (ι := ι) (φ := Unit) κ i) y) (-1) (n - 1)
        (w217279 s p ρ (true, c)) := by
      have e : w217279 s p ρ (true, c) =
          (eval₂ (WittVector.map C) (fun m => w317477 p (w198376 ι κ Unit n s) (w080701.w702044 p) (.inl m)) (ρ c) -
            eval₂ (WittVector.map C)
              (fun m => w300491.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) (w198376 ι κ Unit n s)) y (.inl m)) (ρ c)) +
          -(w317477 p (w198376 ι κ Unit n s) (w080701.w702044 p) (.inr (.inl c)) -
            w300491.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) (w198376 ι κ Unit n s)) y (.inr (.inl c))) := by
        show eval₂ (WittVector.map C) (fun m => w317477 p (w198376 ι κ Unit n s) (w080701.w702044 p) (.inl m)) (ρ c) -
          w317477 p (w198376 ι κ Unit n s) (w080701.w702044 p) (.inr (.inl c)) = _
        rw [h3]; ring
      rw [e]; exact hsub.add (hU _ (by simp [w591434]) rfl).v480196
    have hw : (-(w544844 p n (w233569 κ) (⟨((true, c), j), hj⟩ : v973332 (w663352 κ n)) : ℤ)) = -1 * (p : ℤ) ^ j := by
      simp [w544844, w233569, w663352]
    rw [hw]; exact hE j (by have : j < n := hj; omega)
end split

section w211723
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ n) in
def w837546 : w300491 p κ (v129527 (w080701.w702044 p) (w663352 κ n)) := fun c =>
  w317477 p (w663352 κ n) (w080701.w702044 p) (false, c) + w317477 p (w663352 κ n) (w080701.w702044 p) (true, c)

theorem w519759 (B : v174850 (fun _ : κ => n)) (a : v174850 (w663352 κ n))
    (ha : a ∈ (ev (w080701.w702044 p) (fun _ : κ => n) (w837546 κ n p) (monomial B 1)).support) :
    Finsupp.weight (w544844 p n (Finset.univ : Finset (Bool × κ))) a =
      Finsupp.weight (w544844 p n (Finset.univ : Finset κ)) B := by
  have hK : ∀ (u : v973332 (w663352 κ n) → ℤ) (c : w080701.w702044 p),
      algebraMap (w080701.w702044 p) (v129527 (w080701.w702044 p) (w663352 κ n)) c ∈ (w548559.w178168 (w080701.w702044 p) u).F 0 :=
    fun u c => by rw [MvPolynomial.algebraMap_eq]; exact w548559.w789809 _ c
  apply le_antisymm
  · have hV : ∀ c m, w548559.w265716 (w100584 p (w663352 κ n) (w080701.w702044 p) n Finset.univ) 1 m (w837546 κ n p c) :=
      fun c m => (w008981 p (τ := Bool × κ) (dep := w663352 κ n) (false, c) rfl m).add
        (w008981 p (τ := Bool × κ) (dep := w663352 κ n) (true, c) rfl m)
    have h := w942560 (w100584 p (w663352 κ n) (w080701.w702044 p) n Finset.univ) (hK _)
      (fun v : v973332 (fun _ : κ => n) => (w544844 p n Finset.univ v : ℤ)) (w837546 κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : (w544844 p n Finset.univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 := by simp [w544844]
        rw [e]; exact h1) B
    have h2 := w548559.w731466.1 h a ha
    rw [w548559.w891024, w548559.w891024] at h2
    exact_mod_cast h2
  · have hV : ∀ c m, w548559.w265716 (w548559.w178168 (w080701.w702044 p) fun v : v973332 (w663352 κ n) =>
        -(w544844 p n Finset.univ v : ℤ)) (-1) m (w837546 κ n p c) :=
      fun c m => (w864775 p (τ := Bool × κ) (dep := w663352 κ n) (false, c) rfl m).add
        (w864775 p (τ := Bool × κ) (dep := w663352 κ n) (true, c) rfl m)
    have h := w942560 (w548559.w178168 (w080701.w702044 p) fun v : v973332 (w663352 κ n) => -(w544844 p n Finset.univ v : ℤ))
      (hK _) (fun v : v973332 (fun _ : κ => n) => -(w544844 p n Finset.univ v : ℤ)) (w837546 κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : -(w544844 p n Finset.univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 := by simp [w544844]
        rw [e]; exact h1) B
    have h2 := w548559.w731466.1 h a ha
    rw [w108030, w108030] at h2
    exact_mod_cast neg_le_neg_iff.1 h2

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem w128578 (ρ : κ → MvPolynomial ι (v608917 p)) (B : v174850 (fun _ : κ => n)) :
    ev (w080701.w702044 p) (w663352 κ n) (w217279 s p ρ)
        (ev (w080701.w702044 p) (fun _ : κ => n) (w837546 κ n p) (monomial B 1)) =
      v602423 (κ := κ) (φ := Unit) (s := s) p n (ev (w080701.w702044 p) (fun _ : κ => n) (w345619 p n ρ) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : v129527 (w080701.w702044 p) (w663352 κ n) →+* v129527 (w080701.w702044 p) (w198376 ι κ Unit n s) :=
    (ev (w080701.w702044 p) (w663352 κ n) (w217279 (n := n) s p ρ) :
      v129527 (w080701.w702044 p) (w663352 κ n) →+* v129527 (w080701.w702044 p) (w198376 ι κ Unit n s))
  let ε : v129527 (w080701.w702044 p) (fun _ : ι => n) →+* v129527 (w080701.w702044 p) (w198376 ι κ Unit n s) :=
    (v602423 (ι := ι) (κ := κ) (φ := Unit) (s := s) p n :
      v129527 (w080701.w702044 p) (fun _ : ι => n) →+* v129527 (w080701.w702044 p) (w198376 ι κ Unit n s))
  have hb : ∀ b : Bool, WittVector.truncate n (WittVector.map σ (w317477 p (w663352 κ n) (w080701.w702044 p) (b, c))) =
      WittVector.truncate n (w217279 s p ρ (b, c)) := fun b =>
    w920867 (p := p) (K := w080701.w702044 p) (dep := w663352 κ n) (w217279 (n := n) s p ρ) (b, c)
  have hε : ∀ m, WittVector.map ε (w317477 p (fun _ : ι => n) (w080701.w702044 p) m) =
      w317477 p (w198376 ι κ Unit n s) (w080701.w702044 p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff]
    by_cases hjm : j < n
    · rw [w270364 p (dep := fun _ : ι => n) m hjm,
        w270364 p (dep := w198376 ι κ Unit n s) (.inl m) (show j < w198376 ι κ Unit n s (.inl m) from hjm)]
      show rename (w482171 (κ := κ) (φ := Unit) (s := s) n)
        (X (⟨(m, j), hjm⟩ : v973332 (fun _ : ι => n)) : v129527 (w080701.w702044 p) (fun _ : ι => n)) = _
      exact rename_X _ _
    · rw [w646983 p (dep := fun _ : ι => n) m hjm,
        w646983 p (dep := w198376 ι κ Unit n s) (.inl m) (show ¬ j < w198376 ι κ Unit n s (.inl m) from hjm), map_zero]
  have hC : (WittVector.map (p := p) ε).comp
        (WittVector.map (p := p) (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) (fun _ : ι => n))) =
      WittVector.map (p := p) (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) (w198376 ι κ Unit n s)) := by
    refine RingHom.ext fun w => WittVector.ext fun j => ?_
    simp only [RingHom.comp_apply, WittVector.map_coeff]
    exact MvPolynomial.algHom_C (v602423 (ι := ι) (κ := κ) (φ := Unit) (s := s) p n) _
  have w592256 : WittVector.truncate n (WittVector.map σ (w837546 κ n p c)) =
      WittVector.truncate n (WittVector.map ε (w345619 p n ρ c)) := by
    rw [w345619, hom_eval₂, hC, funext hε, w837546, map_add, map_add, hb, hb, ← map_add]
    congr 1
    show w317477 p (w198376 ι κ Unit n s) (w080701.w702044 p) (.inr (.inl c)) +
      (eval₂ (WittVector.map C) (fun m => w317477 p (w198376 ι κ Unit n s) (w080701.w702044 p) (.inl m)) (ρ c) -
        w317477 p (w198376 ι κ Unit n s) (w080701.w702044 p) (.inr (.inl c))) = _
    ring
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) w592256
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, WittVector.map_coeff] at h
  exact h
end w211723

section mono
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

theorem w256626 (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι (v608917 p))
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : v174850 (w663352 κ n)) :
    ev (w080701.w702044 p) (w663352 κ n) (w217279 (n := n) s p ρ) (monomial a 1) ∈
      w271546 p (w198376 ι κ Unit n s) (w080701.w702044 p) 1 (k * v957260 p (w502878 (Finset.univ : Finset (Bool × κ))) a) := by
  have h := w942560 (K := w080701.w702044 p) (dep := w663352 κ n)
    (w100584 p (w198376 ι κ Unit n s) (w080701.w702044 p) n Finset.univ)
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact w548559.w789809 _ c)
    (fun v : v973332 (w663352 κ n) => (k : ℤ) * (w544844 p n Finset.univ v : ℤ)) (w217279 (n := n) s p ρ) (fun v => by
      have h1 := (w251450 (s := s) (n := n) p hk ρ hρ v.1.1 v.1.2) v.1.2 le_rfl
      have e : (k : ℤ) * (w544844 p n Finset.univ v : ℤ) = (k : ℤ) * (p : ℤ) ^ v.1.2 := by simp [w544844, w663352]
      rw [e]; exact h1) a
  rw [w374564] at h
  refine w606670.2 fun b hb => ?_
  have h2 := w548559.w731466.1 h b hb
  rw [w548559.w891024] at h2
  have h3 : (Finsupp.weight (w544844 p n (Finset.univ : Finset (w534253 ι κ Unit s))) b : ℝ) ≤
      k * (Finsupp.weight (w544844 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) := by exact_mod_cast h2
  have e1 : v957260 p (1 : w534253 ι κ Unit s → ℝ) b = v957260 p (w502878 (Finset.univ : Finset (w534253 ι κ Unit s))) b := by
    congr 1; funext l; simp [w502878]
  rw [e1, w862867 (p := p) (dep := w198376 ι κ Unit n s) (n := n) (w718215 hn) Finset.univ b,
    w862867 (p := p) (dep := w663352 κ n) (n := n) (fun _ => le_rfl) Finset.univ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  calc (Finsupp.weight (w544844 p n (Finset.univ : Finset (w534253 ι κ Unit s))) b : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (w544844 p n (Finset.univ : Finset (w534253 ι κ Unit s))) b : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
          ring
    _ ≤ k * (Finsupp.weight (w544844 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right h3 hp
    _ = _ := by ring

theorem w778643 (hn : 0 < n) (ρ : κ → MvPolynomial ι (v608917 p)) (a : v174850 (w663352 κ n)) :
    ev (w080701.w702044 p) (w663352 κ n) (w217279 (n := n) s p ρ) (monomial a 1) ∈
      w360719 p (w198376 ι κ Unit n s) (w080701.w702044 p) (w502878 (w708541 (ι := ι) (φ := Unit) (s := s) κ))
        (v957260 p (w502878 (w041750 κ)) a) := by
  have h := w942560 (K := w080701.w702044 p) (dep := w663352 κ n)
    (w548559.w178168 (w080701.w702044 p) fun w : v973332 (w198376 ι κ Unit n s) =>
      -(w544844 p n (w708541 (ι := ι) (φ := Unit) (s := s) κ) w : ℤ))
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact w548559.w789809 _ c)
    (fun v : v973332 (w663352 κ n) => -(w544844 p n (w041750 κ) v : ℤ)) (w217279 (n := n) s p ρ) (w036001 p ρ) a
  rw [w108030] at h
  refine w910113.2 fun b hb => ?_
  have h2 := w548559.w731466.1 h b hb
  rw [w108030] at h2
  have h3 : (Finsupp.weight (w544844 p n (w041750 κ)) a : ℝ) ≤
      (Finsupp.weight (w544844 p n (w708541 (ι := ι) (φ := Unit) (s := s) κ)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [w862867 (p := p) (dep := w198376 ι κ Unit n s) (n := n) (w718215 hn) _ b,
    w862867 (p := p) (dep := w663352 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (w544844 p n (w041750 κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (w544844 p n (w041750 κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring

variable {p} in
theorem w113223 (hn : 0 < n) {k : ℕ} (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p))
    (pl : ℕ → ι) (i : Fin s) (g : ι → Fin (w067630 ι n s k + 1)) (a : v174850 (w663352 κ n)) :
    v159054 (w198376 ι κ Unit n s) (w080701.w702044 p) (w197712 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))))
             (ev (w080701.w702044 p) (w663352 κ n) (w217279 (n := n) s p ρ) (monomial a 1)) ∈
      w360719 p (w198376 ι κ Unit n s) (w080701.w702044 p) (w502878 (w591434 (ι := ι) (φ := Unit) κ i))
        (v957260 p (w502878 (w233569 κ)) a) := by
  have h := w942560 (K := w080701.w702044 p) (dep := w663352 κ n)
    (w039200 (w198376 ι κ Unit n s) (w080701.w702044 p) n (w591434 (ι := ι) (φ := Unit) κ i)
      (w197712 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))))
    (fun c => w433221 p _ _ _) (fun v : v973332 (w663352 κ n) => -(w544844 p n (w233569 κ) v : ℤ))
    (w217279 (n := n) s p ρ) (w489557 z ρ pl i g) a
  rw [w108030] at h
  have h' := AddSubgroup.mem_comap.1 h
  refine w910113.2 fun b hb => ?_
  have h2 := w548559.w731466.1 h' b hb
  rw [w108030] at h2
  have h3 : (Finsupp.weight (w544844 p n (w233569 κ)) a : ℝ) ≤
      (Finsupp.weight (w544844 p n (w591434 (ι := ι) (φ := Unit) κ i)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [w862867 (p := p) (dep := w198376 ι κ Unit n s) (n := n) (w718215 hn) _ b,
    w862867 (p := p) (dep := w663352 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (w544844 p n (w233569 κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (w544844 p n (w233569 κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
end mono

section main

theorem w010873 {τ V : Type} [Fintype τ] [DecidableEq τ] (p : ℕ) [Fact p.Prime] (dep : τ → ℕ) (N : ℝ)
    (y : V → τ → v608917 p) (x₀ : w689164 (w667447 τ V)) (l : List (w689164 (w667447 τ V)))
    {q : w722469 p dep (w080701.w702044 p) N} (h₀ : q ∈ w938566 p dep N y x₀) (h : ∀ x ∈ l, q ∈ w938566 p dep N y x) :
    q ∈ w938566 p dep N y (w689164.v350108 x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    show q ∈ w938566 p dep N y x ⊓ w938566 p dep N y (w689164.v350108 x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')⟩

theorem w845182 {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S] (σ : MvPolynomial τ K →ₐ[K] S)
    (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop) [DecidablePred P] :
    σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial a (G.coeff a) = G.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
end main

end w747698

open w747698 in
theorem w725736 : w747698 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ _ _ i B A w231127 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (w534253 ι κ Unit s)) l, 0 ≤ w502878 T l := fun T l => by unfold w502878; split_ifs <;> norm_num
  rw [← w128578 (s := s) p ρ B, w845182 _ _ A (fun a => w864701 k s * N < v957260 p (w502878 (w041750 κ)) a)]
  set G := ev (w080701.w702044 p) (fun _ : κ => n) (w837546 κ n p) (monomial B 1) with hG
  set σ := ev (w080701.w702044 p) (w663352 κ n) (w217279 (n := n) s p ρ) with hσ
  set y := w197712 (s := s) (k := k) n z ρ pl with hy
  have w795580 : ∀ a ∈ G.support, v957260 p (w502878 (Finset.univ : Finset (Bool × κ))) a = v957260 p 1 B := fun a ha => by
    have e1 : v957260 p (1 : κ → ℝ) B = v957260 p (w502878 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [w502878]
    rw [e1, w862867 (p := p) (dep := w663352 κ n) (n := n) (fun _ => le_rfl) _ a,
      w862867 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, w519759 p B a ha]
  have w903384 : ∀ S : Finset (v174850 (w663352 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ w722469 p (w198376 ι κ Unit n s) (w080701.w702044 p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := w256626 (s := s) p hn hk ρ hρ a
      rw [w795580 a (hS ha)] at h1
      have h2 := w294710 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact w516864.2 fun b hb => (w606670.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => w864701 k s * N < v957260 p (w502878 (w041750 κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        w084218 (w198376 ι κ Unit n s) (w080701.w702044 p) (y (.inl ()))
          (w502878 (w708541 (ι := ι) (φ := Unit) (s := s) κ)) (w864701 k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, w290997]
    refine Submodule.sum_mem _ fun a ha => ?_
    have w158765 := (Finset.mem_filter.1 ha).2
    have h1 := w778643 (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ w518310 p (w198376 ι κ Unit n s) (w080701.w702044 p)
        (w502878 (w708541 (ι := ι) (φ := Unit) (s := s) κ)) (w864701 k s * N) :=
      w230301.2 fun b hb => w158765.trans_le (w910113.1 h1 b hb)
    have h3 := w545178 h2 (w910113.2 fun b _ => w073840 (hω _) b : A ∈ w360719 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have w494155 : ∀ g : ι → Fin (w067630 ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ w864701 k s * N < v957260 p (w502878 (w041750 κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        w084218 (w198376 ι κ Unit n s) (w080701.w702044 p) (y (.inr (.inr (i, g))))
          (w502878 (w591434 (ι := ι) (φ := Unit) κ i)) (2 * w864701 k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨w350689, w158765⟩ := Finset.mem_filter.1 ha
    have hsplit : v957260 p (w502878 (Finset.univ : Finset (Bool × κ))) a =
        v957260 p (w502878 (w041750 κ)) a + v957260 p (w502878 (w233569 κ)) a := by
      rw [← w406083]; congr 1; funext w910061
      rcases w910061 with ⟨b, c⟩; cases b <;> simp [w502878, w041750, w233569]
    have hE : 2 * w864701 k s * N < v957260 p (w502878 (w233569 κ)) a := by
      have := w795580 a w350689; push Not at w158765; linarith
    have h1 := w113223 (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ w084218 (w198376 ι κ Unit n s) (w080701.w702044 p) (y (.inr (.inr (i, g))))
        (w502878 (w591434 (ι := ι) (φ := Unit) κ i)) (2 * w864701 k s * N) :=
      Submodule.mem_comap.2 (w230301.2 fun b hb => hE.trans_le (w910113.1 h1 b hb))
    have h3 := w270185 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold w612697
  refine ⟨add_mem (w903384 _ (Finset.filter_subset _ _)) (w903384 _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ w938566 p (w198376 ι κ Unit n s) N y (w915440 κ n i) ⊔ w938566 p (w198376 ι κ Unit n s) N y (w493302 κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, w903384 _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, w903384 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold w915440
  refine w010873 p _ N y _ _ (w494155 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact w494155 g

end w439130.w906888.v285448
