import P.M87160
import P.M04901
import P.M33131

section

noncomputable section
namespace w403962.v823908
open scoped BigOperators
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164)

private theorem w108030 {σ : Type} (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← w548559.w891024]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

private theorem w374564 {σ : Type} (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← w548559.w891024]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

private theorem w372918 {σ K : Type} [CommRing K] (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (w548559.w178168 K fun v => -(w v : ℤ)).F 0 :=
  w548559.w731466.2 fun a _ => by rw [w108030]; exact neg_nonpos.2 (Int.natCast_nonneg _)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem w406083 (ω₁ ω₂ : ι → ℝ) (a : v174850 dep) :
    v957260 p (fun l => ω₁ l + ω₂ l) a = v957260 p ω₁ a + v957260 p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [v957260]
  | add a b ha hb => rw [w763942, w763942, w763942, ha, hb]; ring
  | single v c => simp only [v957260, Finsupp.weight_single, nsmul_eq_mul]; ring

omit [Fact p.Prime] in
private theorem w942560 {S : Type} [CommRing S] [Algebra K S] (Φ : w548559.w560912 S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : v973332 dep → ℤ) (z : w300491 p ι S)
    (hz : ∀ v : v973332 dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : v174850 dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  w548559.w560912.v912193 Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

variable [DecidableEq ι] {n : ℕ}

theorem w821036 (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : v174850 dep) :
    v957260 p (w502878 T) a = Finsupp.weight (w544844 p n T) a * ((p : ℝ) / (p : ℝ) ^ n) := by
  have hp : (p : ℝ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [mul_div_assoc', w965482 hn T a, mul_div_cancel_right₀ _ hp]

private theorem w282489 (hn : ∀ l, dep l ≤ n) (T : Finset ι) {x : ℕ} {P : v129527 K dep}
    (h : P ∈ (w548559.w178168 K fun v => -(w544844 p n T v : ℤ)).F (-(x : ℤ))) :
    P ∈ w360719 p dep K (w502878 T) (x * ((p : ℝ) / (p : ℝ) ^ n)) :=
  w910113.2 fun b hb => by
    have hb' := w548559.w731466.1 h b hb
    rw [w108030, neg_le_neg_iff] at hb'
    rw [w821036 hn]
    gcongr
    exact_mod_cast hb'

end degrees

section w960936
variable (p : ℕ) [Fact p.Prime] {τ : Type} {dep : τ → ℕ} {n : ℕ}

private theorem w835328 (l : τ) {j : ℕ} (hj : j < dep l) :
    (w317477 p dep (w080701.w702044 p) l).coeff j = X (⟨(l, j), hj⟩ : v973332 dep) := by
  simp [w317477, hj]
  rfl

private theorem w139222 (l : τ) {j : ℕ} (hj : dep l ≤ j) :
    (w317477 p dep (w080701.w702044 p) l).coeff j = 0 := by
  simp [w317477, not_lt.2 hj]

variable [DecidableEq τ]

private theorem w543727 (T : Finset τ) (y : w300491 p τ (w080701.w702044 p)) :
    Monotone (w039200 dep (w080701.w702044 p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (w548559.w957124 _ h (AddSubgroup.mem_comap.1 hP))

private theorem w330212 (T : Finset τ) (y : w300491 p τ (w080701.w702044 p))
    (P : v129527 (w080701.w702044 p) dep) : P ∈ (w039200 dep (w080701.w702044 p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (w372918 _ _)

variable [Fintype τ]

private theorem w807504 (l : τ) (hl : dep l = n) (m : ℕ) :
    w548559.w265716 (w100584 p dep (w080701.w702044 p) n Finset.univ) 1 m (w317477 p dep (w080701.w702044 p) l) := by
  simpa [hl] using w278581 (p := p) (K := w080701.w702044 p) (dep := dep) (n := n) .univ l m

private theorem w864775 (l : τ) (hl : dep l = n) (m : ℕ) :
    w548559.w265716 (w548559.w178168 (w080701.w702044 p) fun v : v973332 dep => -(w544844 p n Finset.univ v : ℤ)) (-1) m
      (w317477 p dep (w080701.w702044 p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [w835328 p l hj, show -1 * (p : ℤ) ^ j = -(w544844 p n .univ ⟨(l, j), hj⟩ : ℤ) by
      simp [w544844, hl]]
    exact w548559.w901833 _ _
  · rw [w139222 p l (not_lt.1 hj)]; exact zero_mem _

end w960936

section split
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ}
  (p : ℕ) [Fact p.Prime]

variable (κ n) in
def w351883 : Bool × κ → ℕ := fun _ => n

variable (κ) in
def w266253 : Finset (Bool × κ) := Finset.univ.filter fun w910061 => w910061.1 = false

variable (κ) in
def w805291 : Finset (Bool × κ) := Finset.univ.filter fun w910061 => w910061.1 = true

variable (φ n s) in
def w481935 (ρ : κ → MvPolynomial ι ℤ) :
    w300491 p (Bool × κ) (v129527 (w080701.w702044 p) (w651953 ι κ φ n s)) := fun w910061 =>
  if w910061.1 then aeval (fun m => w317477 p (w651953 ι κ φ n s) (w080701.w702044 p) (.inl m)) (ρ w910061.2) -
      w317477 p (w651953 ι κ φ n s) (w080701.w702044 p) (.inr (.inl w910061.2))
  else w317477 p (w651953 ι κ φ n s) (w080701.w702044 p) (.inr (.inl w910061.2))

private theorem w314015 (ρ : κ → MvPolynomial ι ℤ)
    (v : v973332 (w351883 κ n)) :
    (w481935 φ n s p ρ v.1.1).coeff v.1.2 ∈
      (w548559.w178168 (w080701.w702044 p) fun w : v973332 (w651953 ι κ φ n s) =>
        -(w544844 p n (w962057 (ι := ι) (φ := φ) (s := s) κ) w : ℤ)).F
        (-(w544844 p n (w266253 κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  cases b
  · have hj' : j < w651953 ι κ φ n s (.inr (.inl c)) := hj
    have hw : (w544844 p n (w266253 κ) ⟨((false, c), j), hj⟩ : ℤ) =
        w544844 p n (w962057 (ι := ι) (φ := φ) (s := s) κ) ⟨(.inr (.inl c), j), hj'⟩ := by
      have h1 : (false, c) ∈ w266253 κ := by simp [w266253]
      have h2 : (.inr (.inl c) : w988133 ι κ φ s) ∈ w962057 κ := by simp [w962057]
      simp only [w544844, h1, h2, ↓reduceIte]
      rfl
    rw [hw, show (w481935 φ n s p ρ (false, c)).coeff j = X ⟨(.inr (.inl c), j), hj'⟩ from
      w835328 p _ hj']
    exact w548559.w901833 _ _
  · rw [show (w544844 p n (w266253 κ) ⟨((true, c), j), hj⟩ : ℤ) = 0 by simp [w544844, w266253]]
    exact w372918 _ _

private theorem w848041 (hn : 0 < n) {k : ℕ} (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (w300870 ι n s k + 1)) (v : v973332 (w351883 κ n)) :
    (w481935 φ n s p ρ v.1.1).coeff v.1.2 ∈
      (w039200 (w651953 ι κ φ n s) (w080701.w702044 p) n (w692926 κ i)
        (w664217 p _ (w193424 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))).F
        (-(w544844 p n (w805291 κ) v : ℤ)) := by
  let y := w664217 p (w080701.w702044 p) (w193424 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))))
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  cases b
  · rw [show (w544844 p n (w805291 κ) ⟨((false, c), j), hj⟩ : ℤ) = 0 by simp [w544844, w805291]]
    exact w330212 p _ _ _
  let w093081 := w300491.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) (w651953 ι κ φ n s)) y
  have hU : ∀ l ∈ w692926 κ i, w651953 ι κ φ n s l = n →
      w548559.w265716 (w039200 (w651953 ι κ φ n s) (w080701.w702044 p) n (w692926 κ i) y) (-1) (n - 1)
        (w317477 p (w651953 ι κ φ n s) (w080701.w702044 p) l - w093081 l) := fun l hl hd => by
    exact (w651624 (p := p) (K := w080701.w702044 p) (dep := w651953 ι κ φ n s) (n := n)
      (w692926 κ i) y l (m := n - 1) (by rw [hd]; omega)).v712382 (by simp [hl, hd])
  have w924030 : ∀ l, w093081 l = ((w193424 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l : ℤ) :
      WittVector p _) := fun l => map_intCast (WittVector.map _) _
  have w770969 : aeval (fun m => w093081 (.inl m)) (ρ c) = w093081 (.inr (.inl c)) := by
    rw [show (fun m => w093081 (.inl m)) = w664217 p _ fun m =>
      w193424 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) (.inl m) from
      funext fun m => w924030 (.inl m), w600693.w126766, w924030]
    rfl
  have hsub := w600693.w032307 (w543727 p (w692926 κ i) y)
    (by norm_num : (-1 : ℤ) ≤ 0) (c := fun m => w093081 (.inl m))
    (u := fun m => w317477 p (w651953 ι κ φ n s) (w080701.w702044 p) (.inl m))
    (fun m => by rw [w924030]; exact w600693.w266792 _)
    (fun m => hU (.inl m) (by simp [w692926]) rfl) (ρ c)
  have he : w481935 φ n s p ρ (true, c) = (aeval (fun m => w317477 p (w651953 ι κ φ n s)
      (w080701.w702044 p) (.inl m)) (ρ c) - aeval (fun m => w093081 (.inl m)) (ρ c)) +
      -(w317477 p (w651953 ι κ φ n s) (w080701.w702044 p) (.inr (.inl c)) - w093081 (.inr (.inl c))) := by
    rw [w770969]; simp only [w481935, ↓reduceIte]; ring
  rw [show -(w544844 p n (w805291 κ) ⟨((true, c), j), hj⟩ : ℤ) = -1 * (p : ℤ) ^ j by
    simp [w544844, w805291, w351883], he]
  exact (hsub.add (hU _ (by simp [w692926]) rfl).v480196) j (by have : j < n := hj; omega)

variable (κ n) in
def w837546 : w300491 p κ (v129527 (w080701.w702044 p) (w351883 κ n)) := fun c =>
  w317477 p (w351883 κ n) (w080701.w702044 p) (false, c) +
    w317477 p (w351883 κ n) (w080701.w702044 p) (true, c)

theorem w624901 (B : v174850 (fun _ : κ => n)) (a : v174850 (w351883 κ n))
    (ha : a ∈ (ev (w080701.w702044 p) (fun _ : κ => n) (w837546 κ n p) (monomial B 1)).support) :
    Finsupp.weight (w544844 p n (.univ : Finset (Bool × κ))) a =
      Finsupp.weight (w544844 p n (.univ : Finset κ)) B := by
  apply le_antisymm
  · have h := w942560 (w100584 p (w351883 κ n) (w080701.w702044 p) n .univ)
      (w548559.w789809 _) (fun v => (w544844 p n .univ v : ℤ)) (w837546 κ n p) (fun v => by
        rw [show (w544844 p n .univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 by simp [w544844]]
        exact ((w807504 p (dep := w351883 κ n) (false, v.1.1) rfl v.1.2).add
          (w807504 p (dep := w351883 κ n) (true, v.1.1) rfl v.1.2)) v.1.2 le_rfl) B
    have h2 := w548559.w731466.1 h a ha
    rw [w548559.w891024, w548559.w891024] at h2
    exact_mod_cast h2
  · have h := w942560
      (w548559.w178168 (w080701.w702044 p) fun v : v973332 (w351883 κ n) => -(w544844 p n .univ v : ℤ))
      (w548559.w789809 _) (fun v => -(w544844 p n .univ v : ℤ)) (w837546 κ n p) (fun v => by
        rw [show -(w544844 p n .univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 by simp [w544844]]
        exact ((w864775 p (dep := w351883 κ n) (false, v.1.1) rfl v.1.2).add
          (w864775 p (dep := w351883 κ n) (true, v.1.1) rfl v.1.2)) v.1.2 le_rfl) B
    have h2 := w548559.w731466.1 h a ha
    rw [w108030, w108030, neg_le_neg_iff] at h2
    exact_mod_cast h2

omit [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] in
theorem w843113 (ρ : κ → MvPolynomial ι ℤ) (B : v174850 (fun _ : κ => n)) :
    ev (w080701.w702044 p) (w351883 κ n) (w481935 φ n s p ρ)
        (ev (w080701.w702044 p) (fun _ : κ => n) (w837546 κ n p) (monomial B 1)) =
      w928214 (κ := κ) (φ := φ) (s := s) p n (ev (w080701.w702044 p) (fun _ : κ => n)
        (fun c => aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ c)) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : v129527 (w080701.w702044 p) (w351883 κ n) →+* v129527 (w080701.w702044 p) (w651953 ι κ φ n s) :=
    (ev (w080701.w702044 p) (w351883 κ n) (w481935 φ n s p ρ)).toRingHom
  let ε : v129527 (w080701.w702044 p) (fun _ : ι => n) →+* v129527 (w080701.w702044 p) (w651953 ι κ φ n s) :=
    (w928214 (κ := κ) (φ := φ) (s := s) p n).toRingHom
  have hε : ∀ m, WittVector.map ε (w317477 p (fun _ : ι => n) (w080701.w702044 p) m) =
      w317477 p (w651953 ι κ φ n s) (w080701.w702044 p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    by_cases hjm : j < n
    · rw [WittVector.map_coeff, w835328 p (dep := fun _ : ι => n) m hjm,
        w835328 p (dep := w651953 ι κ φ n s) (.inl m) hjm]
      exact rename_X _ _
    · simp [w317477, hjm, ε, w928214, w651953]
  have w592256 : WittVector.truncate n (WittVector.map σ (w837546 κ n p c)) =
      WittVector.truncate n
        (WittVector.map ε (aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ c))) := by
    have hb : ∀ b : Bool, WittVector.truncate n
        (WittVector.map σ (w317477 p (w351883 κ n) (w080701.w702044 p) (b, c))) =
        WittVector.truncate n (w481935 φ n s p ρ (b, c)) := fun b =>
      w920867 (dep := w351883 κ n) (w481935 φ n s p ρ) (b, c)
    rw [w600693.w104209, funext hε, w837546, map_add, map_add, hb, hb, ← map_add]
    congr 1
    simp [w481935]
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) w592256
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
    WittVector.map_coeff] at h

theorem w047036 (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k)
    (ρ : κ → MvPolynomial ι ℤ) (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : v174850 (w351883 κ n)) :
    ev (w080701.w702044 p) (w351883 κ n) (w481935 φ n s p ρ) (monomial a 1) ∈
      w271546 p (w651953 ι κ φ n s) (w080701.w702044 p) (w502878 .univ) (k * v957260 p (w502878 .univ) a) := by
  have hm : Monotone (w100584 p (w651953 ι κ φ n s) (w080701.w702044 p) n .univ).F :=
    w548559.w957124 _
  have hw : ∀ l : w988133 ι κ φ s, w651953 ι κ φ n s l = n → ∀ m, w548559.w265716
      (w100584 p _ (w080701.w702044 p) n .univ) 1 m (w317477 p _ (w080701.w702044 p) l) :=
    fun l hl m => w807504 p l hl m
  have hsplit : ∀ w910061 m, w548559.w265716 (w100584 p _ (w080701.w702044 p) n .univ) k m
      (w481935 φ n s p ρ w910061) := fun ⟨b, c⟩ m => by
    have hy := (hw (.inr (.inl c)) rfl m).mono hm (by exact_mod_cast hk : (1 : ℤ) ≤ k)
    cases b
    · exact hy
    · have hr := w600693.w724631 hm zero_le_one (fun l => hw (.inl l) rfl m) (hρ c)
      change w548559.w265716 _ _ _ (_ - _)
      rw [sub_eq_add_neg]
      exact (hr.v712382 (by ring)).add hy.v480196
  have h := w942560 (w100584 p (w651953 ι κ φ n s) (w080701.w702044 p) n .univ)
    (w548559.w789809 _)
    (fun v => (k : ℤ) * (w544844 p n .univ v : ℤ)) (w481935 φ n s p ρ) (fun v => by
      rw [show (k : ℤ) * (w544844 p n .univ v : ℤ) = k * (p : ℤ) ^ v.1.2 by simp [w544844, w351883]]
      exact hsplit v.1.1 v.1.2 v.1.2 le_rfl) a
  rw [w374564] at h
  refine w606670.2 fun b hb => ?_
  have h2 := w548559.w731466.1 h b hb
  rw [w548559.w891024] at h2
  rw [w821036 (w970017 hn), w821036 (dep := w351883 κ n) (fun _ => le_rfl),
    ← mul_assoc]
  gcongr
  exact_mod_cast h2

theorem w772163 (hn : 0 < n) (ρ : κ → MvPolynomial ι ℤ)
    (a : v174850 (w351883 κ n)) :
    ev (w080701.w702044 p) (w351883 κ n) (w481935 φ n s p ρ) (monomial a 1) ∈
      w360719 p (w651953 ι κ φ n s) (w080701.w702044 p) (w502878 (w962057 κ))
        (v957260 p (w502878 (w266253 κ)) a) := by
  have h := w942560 (K := w080701.w702044 p) _
    (w548559.w789809 _)
    _ (w481935 φ n s p ρ) (w314015 p ρ) a
  rw [w108030] at h
  rw [w821036 (dep := w351883 κ n) (fun _ => le_rfl)]
  exact w282489 (w970017 hn) _ h

theorem w759950 (hn : 0 < n) {k : ℕ} (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (w300870 ι n s k + 1)) (a : v174850 (w351883 κ n)) :
    v159054 (w651953 ι κ φ n s) (w080701.w702044 p)
             (w664217 p _ (w193424 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
             (ev (w080701.w702044 p) (w351883 κ n) (w481935 φ n s p ρ) (monomial a 1)) ∈
      w360719 p (w651953 ι κ φ n s) (w080701.w702044 p) (w502878 (w692926 κ i))
        (v957260 p (w502878 (w805291 κ)) a) := by
  have h := w942560 (K := w080701.w702044 p) _ (fun _ => w330212 p _ _ _) _
    (w481935 φ n s p ρ)
    (w848041 p hn z ρ u i g) a
  rw [w108030] at h
  rw [w821036 (dep := w351883 κ n) (fun _ => le_rfl)]
  exact w282489 (w970017 hn) _ (AddSubgroup.mem_comap.1 h)

end split

private theorem w039775 (p : ℕ) [Fact p.Prime] {τ V : Type} [DecidableEq τ]
    (dep : τ → ℕ) (N : ℝ) (y : V → τ → ℤ) (x₀ : w689164 (w439130.w667447 τ V)) (l : List (w689164 (w439130.w667447 τ
        V)))
    {q : w722469 p dep (w080701.w702044 p) N} (h₀ : q ∈ w439130.w949381.w465421 p dep N y x₀)
    (h : ∀ x ∈ l, q ∈ w439130.w949381.w465421 p dep N y x) :
    q ∈ w439130.w949381.w465421 p dep N y (w689164.v350108 x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    change q ∈ w439130.w949381.w465421 p dep N y x ⊓ w439130.w949381.w465421 p dep N y (w689164.v350108 x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (.tail _ hx')⟩

theorem w293844 {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (σ : MvPolynomial τ K →ₐ[K] S) (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop)
    [DecidablePred P] :
    σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem w983209 : w966416 := by
  intro hmono ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ hcong i B A w231127 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (w988133 ι κ φ s)) l, 0 ≤ w502878 T l := fun T l => by
    unfold w502878; split_ifs <;> norm_num
  have w245098 : ∀ v l, w193424 (s := s) (k := k) n z ρ u v l ≡ y' v l
      [ZMOD (p : ℤ) ^ w651953 ι κ φ n s l] := fun v l =>
    (hcong v l).symm.of_dvd (pow_dvd_pow _ (w970017 hn l))
  rw [← w843113 p ρ B,
    w293844 _ _ A (fun a => w004386 k s * N < v957260 p (w502878 (w266253 κ)) a)]
  set G := ev (w080701.w702044 p) (fun _ : κ => n) (w837546 κ n p) (monomial B 1)
  set σ := ev (w080701.w702044 p) (w351883 κ n) (w481935 φ n s p ρ)
  have w795580 : ∀ a ∈ G.support, v957260 p (w502878 .univ) a = v957260 p 1 B := fun a ha => by
    rw [show (1 : κ → ℝ) = w502878 .univ from funext fun l => by simp [w502878],
      w821036 (dep := w351883 κ n) (fun _ => le_rfl),
      w821036 (dep := fun _ : κ => n) (fun _ => le_rfl),
      w624901 p B a ha]
  have w903384 : ∀ S ⊆ G.support, ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈
      w722469 p (w651953 ι κ φ n s) (w080701.w702044 p) N := fun S hS =>
    Submodule.sum_mem _ fun a ha => by
      have h1 := w047036 (φ := φ) (s := s) p hn hk ρ hρ a
      rw [w795580 a (hS ha), show (w502878 .univ : w988133 ι κ φ s → ℝ) = 1 from
        funext fun l => by simp [w502878]] at h1
      have h2 := w294710 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact w516864.2 fun b hb => (w606670.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => w004386 k s * N < v957260 p (w502878 (w266253 κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        w084218 (w651953 ι κ φ n s) (w080701.w702044 p) (w664217 p _ (y' (.inl ())))
          (w502878 (w962057 κ)) (w004386 k s * N) := by
    refine hmono p _ (w193424 (s := s) (k := k) n z ρ u (.inl ())) _ _ _ _
      (fun l _ => w245098 _ l) subset_rfl ?_
    rw [show w664217 p (w080701.w702044 p) (w193424 (s := s) (k := k) n z ρ u (.inl ())) = 0 from
      funext fun l => by simp [w664217, w193424], w290997]
    refine Submodule.sum_mem _ fun a ha => ?_
    have h1 : σ (monomial a 1) ∈ w518310 p (w651953 ι κ φ n s) (w080701.w702044 p)
        (w502878 (w962057 κ)) (w004386 k s * N) :=
      w230301.2 fun b hb => (Finset.mem_filter.1 ha).2.trans_le
        (w910113.1 (w772163 (φ := φ) (s := s) p hn ρ a) b hb)
    have h2 := w545178 h1 (w910113.2 fun b _ => w073840 (hω _) b : A ∈ w360719 p _ _ _ 0)
    rw [add_zero] at h2
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h2
  have w494155 : ∀ g : ι → Fin (w300870 ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ w004386 k s * N < v957260 p (w502878 (w266253 κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        w084218 (w651953 ι κ φ n s) (w080701.w702044 p) (w664217 p _ (y' (.inr (.inr (i, g)))))
          (w502878 (w692926 κ i)) (2 * w004386 k s * N) := fun g => by
    refine hmono p _ (w193424 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) _ _ _ _
      (fun l _ => w245098 _ l) subset_rfl (Submodule.sum_mem _ fun a ha => ?_)
    obtain ⟨w350689, w158765⟩ := Finset.mem_filter.1 ha
    have hsplit : v957260 p (w502878 .univ) a =
        v957260 p (w502878 (w266253 κ)) a + v957260 p (w502878 (w805291 κ)) a := by
      rw [← w406083]; congr 1; funext ⟨b, c⟩
      cases b <;> simp [w502878, w266253, w805291]
    have hE : 2 * w004386 k s * N < v957260 p (w502878 (w805291 κ)) a := by
      have := w795580 a w350689; have := not_lt.1 w158765; linarith
    have h1 : σ (monomial a 1) ∈ w084218 (w651953 ι κ φ n s) (w080701.w702044 p)
        (w664217 p _ (w193424 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (w502878 (w692926 κ i)) (2 * w004386 k s * N) :=
      Submodule.mem_comap.2 (w230301.2 fun b hb =>
        hE.trans_le (w910113.1 (w759950 p hn z ρ u i g a) b hb))
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (w270185 (hω _) h1 A)
  refine ⟨add_mem (w903384 _ (Finset.filter_subset _ _)) (w903384 _ (Finset.filter_subset _ _)), ?_⟩
  change _ ∈ w439130.w949381.w465421 p (w651953 ι κ φ n s) N y' (w140159 κ n i) ⊔
    w439130.w949381.w465421 p (w651953 ι κ φ n s) N y' (w534803 κ n)
  refine Submodule.mem_sup.2
    ⟨⟨_, w903384 _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, w903384 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  refine w039775 p _ N y' _ _ (w494155 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact w494155 g

end w403962.v823908
