import P.M76233
import P.M60306

noncomputable section

namespace w403962.w957938
open w357961 w357961.w560388.w846893 MvPolynomial

section w109966
variable {p : ℕ} [Fact p.Prime]

def w852681 {S : Type} [CommRing S] (Φ : w548559.w560912 S) (m : ℕ) : w548559.w560912 (WittVector p S) where
  F γ := { carrier := {a | w548559.w265716 Φ γ m a}
           zero_mem' := w548559.w265716.v665726
           add_mem' := fun ha hb => w548559.w265716.add ha hb
           neg_mem' := fun ha => w548559.w265716.v480196 ha }
  one := w548559.w265716.v122109
  mul := fun ha hb => w548559.w265716.mul ha hb

theorem w258332 {S : Type} [CommRing S] {Φ : w548559.w560912 S} (hΦ : Monotone Φ.F) (m : ℕ) :
    Monotone (w852681 (p := p) Φ m).F := fun _ _ h _ ha => w548559.w265716.mono hΦ ha h

def w092275 (p : ℕ) (S : Type) [CommRing S] (κ : Type) (n : ℕ) : w548559.w560912 (v129527 S fun _ : κ => n) :=
  w548559.w178168 S fun v => -w724118 p v

omit [Fact p.Prime] in
private theorem w049425 {ι : Type} {dep : ι → ℕ} (a : v174850 dep) :
    Finsupp.weight (fun v : v973332 dep => -w724118 p v) a = -Finsupp.weight (w724118 p) a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_neg, Finset.sum_neg_distrib]

omit [Fact p.Prime] in
theorem w235771 {S κ : Type} [CommRing S] {n : ℕ} (P : v129527 S fun _ : κ => n) :
    P ∈ (w092275 p S κ n).F 0 := by
  refine w548559.w731466.2 fun a _ => ?_
  rw [w049425, neg_nonpos]
  exact w415493 a

theorem w574279 {S κ : Type} [CommRing S] [Finite κ] {m j : ℕ}
    {P : v129527 S fun _ : κ => m + 1} (h : P ∈ w360719 p (fun _ : κ => m + 1) S 1 ((p : ℝ) ^ j / p ^ m)) :
    P ∈ (w092275 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  refine w548559.w731466.2 fun a ha => ?_
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 : (p : ℝ) ^ j / p ^ m ≤ v957260 p 1 a :=
    (mem_restrictSupport_iff _).1 h (Finset.mem_coe.2 ha)
  have h2 : (p : ℝ) ^ j * p ≤ p * Finsupp.weight (w724118 p) a := by
    rw [← w615456]
    calc (p : ℝ) ^ j * p = p ^ j / p ^ m * p ^ (m + 1) := by field_simp; ring
      _ ≤ v957260 p 1 a * p ^ (m + 1) := by gcongr
  have h3 : (p : ℝ) ^ j ≤ Finsupp.weight (w724118 p) a :=
    le_of_mul_le_mul_left (by linarith) hp
  have h4 : (p : ℤ) ^ j ≤ Finsupp.weight (w724118 p) a := by exact_mod_cast h3
  rw [w049425]
  linarith

omit [Fact p.Prime] in
theorem w345947 {S κ : Type} [CommRing S] {m j : ℕ} (i : κ) (hj : j ≤ m) :
    (w317477 p (fun _ : κ => m + 1) S i).coeff j ∈ (w092275 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have h : (w317477 p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [w317477, hj]
  rw [h]
  simpa [w724118, w092275] using
    w548559.w901833 (R := S) (fun v : v973332 (fun _ : κ => m + 1) => -w724118 p v)
      ⟨(i, j), Nat.lt_succ_of_le hj⟩

theorem w078448 {S A κ : Type} [CommRing S] [CommRing A] {m : ℕ} (g : S →+* A)
    (ε : κ → WittVector p A) (i : κ) :
    WittVector.truncate (m + 1)
        (WittVector.map (eval₂Hom g fun x : v973332 (fun _ : κ => m + 1) => (ε x.1.1).coeff x.1.2)
          (w317477 p (fun _ : κ => m + 1) S i)) = WittVector.truncate (m + 1) (ε i) := by
  refine w548559.w763967.2 fun j hj => ?_
  have h : (w317477 p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [w317477, hj]
  rw [WittVector.map_coeff, h]
  exact eval₂Hom_X' _ _ _

theorem w547684 {A κ K : Type} [CommRing A] [Field K] [Algebra K A] [Finite κ]
    {m t : ℕ} (ε : w300491 p κ A)
    (hε : ∀ J : v174850 fun _ : κ => m + 1, (t : ℝ) ≤ v957260 p 1 J → ev K _ ε (monomial J 1) = 0)
    (x : v973332 (fun _ : κ => m + 1)) : IsNilpotent ((ε x.1.1).coeff x.1.2) := by
  refine ⟨t * p ^ (m + 1), ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have w795580 : (t : ℝ) ≤ v957260 p 1 (Finsupp.single x (t * p ^ (m + 1))) := by
    have h := w615456 (p := p) (m + 1) (Finsupp.single x (t * p ^ (m + 1)))
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul, w724118] at h
    push_cast at h
    have hd : v957260 p 1 (Finsupp.single x (t * p ^ (m + 1))) = t * (p * p ^ x.1.2) := by
      apply mul_right_cancel₀ (pow_pos (by linarith : (0 : ℝ) < p) (m + 1)).ne'
      rw [h]; ring
    rw [hd]
    exact le_mul_of_one_le_right t.cast_nonneg
      (one_le_mul_of_one_le_of_one_le hp1 (one_le_pow₀ hp1))
  have h0 := hε _ w795580
  simp only [ev, aeval_monomial, map_one, one_mul] at h0
  rwa [Finsupp.prod_single_index (by simp)] at h0

end w109966

def w507173 {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  a.support.sup fun k => (a.coeff k).totalDegree + k

def w844393 (ν κ A : Type) [CommRing A] [Fintype ν] : Ideal (MvPolynomial (ν ⊕ κ) A) where
  carrier := {P | ∀ a ∈ P.support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)}
  zero_mem' := by simp
  add_mem' := fun {P Q} hP hQ a ha => by
    classical
    rcases Finset.mem_union.mp (support_add ha) with h | h
    exacts [hP a h, hQ a h]
  smul_mem' := fun c {P} hP a ha => by
    classical
    rw [smul_eq_mul] at ha
    obtain ⟨d, -, e, he, rfl⟩ := Finset.mem_add.mp (support_mul c P ha)
    rcases hP e he with ⟨k, hk⟩ | h
    · exact .inl ⟨k, by simp only [Finsupp.add_apply]; omega⟩
    · exact .inr (h.trans (Finset.sum_le_sum fun l _ => by simp))

def w087034 {R : Type} [CommRing R] (𝔉 : w548559.w560912 R) (htop : ∀ a, a ∈ 𝔉.F 0) (x : ℤ) : Ideal R where
  carrier := 𝔉.F x
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' := fun c a ha => by simpa using 𝔉.mul (htop c) ha

section evaluation
variable {γ ι B B' : Type} [CommRing B] [CommRing B']

theorem w377777 (g : B →+* B') (c : γ → B) (x : ι → B) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    g (w002467 c x Q) = w002467 (g ∘ c) (g ∘ x) Q := by
  change (g.comp (eval₂Hom (Int.castRingHom B) (Sum.elim c x))) Q = _
  rw [comp_eval₂Hom, RingHom.ext_int (g.comp (Int.castRingHom B)) (Int.castRingHom B')]
  have : (fun i => g (Sum.elim c x i)) = Sum.elim (g ∘ c) (g ∘ x) :=
    funext fun i => by cases i <;> rfl
  rw [this]
  rfl

theorem w417466 (g : B →+* B') (c : γ → B) (x : ι → B) (Θ : B)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    g (w678977 c x Θ a) = w678977 (g ∘ c) (g ∘ x) (g Θ) a := by
  rw [w678977, Polynomial.hom_eval₂, w678977]
  congr 1
  exact RingHom.ext fun Q => w377777 g c x Q

private theorem w334239 (𝔉 : w548559.w560912 B) (w846735 : Monotone 𝔉.F) {c : γ → B} {x : ι → B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    w002467 c x Q ∈ 𝔉.F Q.totalDegree := by
  rw [w002467, coe_eval₂Hom, eval₂_eq]
  refine sum_mem fun a ha => ?_
  have w573381 : ∀ v, Sum.elim c x v ∈ 𝔉.F 1 := fun v => by cases v <;> simp [hc, hx]
  have h := 𝔉.mul (w548559.w560912.v456241 𝔉 (Q.coeff a))
    (w548559.w560912.v227210 𝔉 fun i (_ : i ∈ a.support) => w548559.w560912.pow 𝔉 (w573381 i) (a i))
  refine w846735 ?_ (by simpa using h)
  have := le_totalDegree ha
  rw [Finsupp.sum] at this
  exact_mod_cast this

private theorem w064470 (𝔉 : w548559.w560912 B) (w846735 : Monotone 𝔉.F) {c : γ → B} {x : ι → B} {Θ : B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (hΘ : Θ ∈ 𝔉.F 1)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w678977 c x Θ a ∈ 𝔉.F (w507173 a) := by
  rw [w678977, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun k hk => w846735 ?_ (𝔉.mul (w334239 𝔉 w846735 hc hx (a.coeff k))
    (by simpa using w548559.w560912.pow 𝔉 hΘ k))
  exact_mod_cast Finset.le_sup (f := fun k => (a.coeff k).totalDegree + k) hk

private theorem w409913 (I : Ideal B) (c : γ → B) {x x' : ι → B} (hx : ∀ i, x i - x' i ∈ I)
    (Q : MvPolynomial (γ ⊕ ι) ℤ) : w002467 c x Q - w002467 c x' Q ∈ I := by
  have h : Ideal.Quotient.mk I ∘ x = Ideal.Quotient.mk I ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, w377777, w377777, h]

private theorem w339912 (I : Ideal B) (c : γ → B) {x x' : ι → B} {Θ w223361 : B}
    (hx : ∀ i, x i - x' i ∈ I) (hΘ : Θ - w223361 ∈ I) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w678977 c x Θ a - w678977 c x' w223361 a ∈ I := by
  have h : Ideal.Quotient.mk I ∘ x = Ideal.Quotient.mk I ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, w417466, w417466, h, Ideal.Quotient.eq.2 hΘ]

private theorem w888958 {ν κ A : Type} [CommRing A] [Fintype ν] (k : κ) :
    (X (.inr k) : MvPolynomial (ν ⊕ κ) A) ∈ w844393 ν κ A := by
  classical
  intro a ha
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  · exact .inl ⟨k, by simp [← h]⟩
  · exact absurd rfl ha

private theorem w060716 {ν κ A : Type} [CommRing A] [Fintype ν] (u : ν) :
    (X (.inl u) : MvPolynomial (ν ⊕ κ) A) ^ 2 ∈ w844393 ν κ A := by
  classical
  intro a ha
  rw [X_pow_eq_monomial, mem_support_iff, coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    refine .inr ?_
    calc 2 = (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl u) := by simp
      _ ≤ ∑ l, (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l) :=
        Finset.single_le_sum (f := fun l => (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  · exact absurd rfl ha

private theorem w870448 {ν κ A : Type} [CommRing A] [Fintype ν] (u : ν)
    (c : γ → MvPolynomial (ν ⊕ κ) A) (x : ι → MvPolynomial (ν ⊕ κ) A)
    (Θ : MvPolynomial (ν ⊕ κ) A) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w678977 c x (Θ + X (.inl u)) a - w678977 c x Θ a -
      w678977 c x Θ (Polynomial.derivative a) * X (.inl u) ∈ w844393 ν κ A := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hy : Ideal.Quotient.mk (w844393 ν κ A) (X (.inl u)) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact w060716 u
  rw [map_sub, map_sub, map_mul, w417466, w417466, w417466, map_add]
  simp only [w678977, ← Polynomial.eval_map]
  rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ hy, Polynomial.derivative_map]
  ring

end evaluation

section equations
variable {γ Φ B : Type} {s : ℕ} (𝓜 : w759676.w972680 γ s Φ B)

def w152042 : ℕ :=
  max (1 + max (w507173 𝓜.W) (w507173 (Polynomial.derivative 𝓜.W)))
    (2 + 𝓜.dl.totalDegree)

def w257417 [Fintype Φ] : ℕ :=
  Finset.univ.sup (fun f => w507173 (𝓜.el f)) + 2 + 2 * w152042 𝓜

variable {S : Type} [CommRing S]

def w146661 (c : γ → S) (T : Fin s → S) (Θ w341183 : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C w341183 * (w678977 (C ∘ c) (fun i => C (T i) + X (.inr i)) (C Θ + X (.inl ())) 𝓜.W -
    w678977 (C ∘ c) (C ∘ T) (C Θ) 𝓜.W -
    w678977 (C ∘ c) (C ∘ T) (C Θ) (Polynomial.derivative 𝓜.W) * X (.inl ()))

def w611731 (c : γ → S) (T : Fin s → S) (vb : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C vb * (w002467 (C ∘ c)
      (fun i => C (T i) + X (.inr i)) 𝓜.dl - w002467 (C ∘ c) (C ∘ T) 𝓜.dl) *
    (C vb + X (.inl ()))

def w687699 (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S) (f : Φ) :
    S :=
  v (𝓜.inv f) *
    (w678977 c
        (fun i => T i + ε i) (Θ + η) (𝓜.el f) * (vb + η') - w678977 c T Θ (𝓜.el f) * vb)

theorem w706544 (c : γ → S) (T : Fin s → S) (Θ w341183 : S) :
    w146661 𝓜 c T Θ w341183 ∈ w844393 Unit (Fin s) S := by
  have h1 := w339912 (w844393 Unit (Fin s) S) (C ∘ c)
    (x := fun i => C (T i) + X (.inr i)) (x' := C ∘ T) (Θ := C Θ + X (.inl ()))
    (w223361 := C Θ + X (.inl ()))
    (fun i => by simpa using w888958 (ν := Unit) (A := S) i) (by simp) 𝓜.W
  have h2 := w870448 (κ := Fin s) () (C ∘ c) (C ∘ T) (C Θ) 𝓜.W
  rw [w146661]
  convert Ideal.mul_mem_left _ (-C w341183) (add_mem h1 h2) using 2
  ring

theorem w492902 (c : γ → S) (T : Fin s → S) (vb : S) :
    w611731 𝓜 c T vb ∈ w844393 Unit (Fin s) S := by
  have h := w409913 (w844393 Unit (Fin s) S) (C ∘ c)
    (x := fun i => C (T i) + X (.inr i)) (x' := C ∘ T)
    (fun i => by simpa using w888958 (ν := Unit) (A := S) i) 𝓜.dl
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h)

section w353121
variable (𝔉 : w548559.w560912 S) (w846735 : Monotone 𝔉.F) {c : γ → S} {T : Fin s → S}
include w846735

theorem w850074 (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {Θ w341183 : S}
    (hΘ : Θ ∈ 𝔉.F 1) (w806057 : w341183 ∈ 𝔉.F 1) :
    w146661 𝓜 c T Θ w341183 ∈ (w739323 𝔉 0).F (w152042 𝓜) := by
  have hm := w405972 w846735 (σ := Unit ⊕ Fin s) 0
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ (w739323 𝔉 0).F 1 :=
    fun v => hm zero_le_one (w300543 v (by simp))
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ (w739323 𝔉 0).F 1 :=
    w890533 0
  have hc' : ∀ g, (C ∘ c) g ∈ (w739323 𝔉 0).F 1 := fun g => hC (hc g)
  have h1 := w064470 _ hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i)))
    (add_mem (hC hΘ) (hX (.inl ()))) 𝓜.W
  have h2 := w064470 _ hm hc' (fun i => hC (hT i)) (hC hΘ) 𝓜.W
  have h3 := (w739323 𝔉 0).mul
    (w064470 _ hm hc' (fun i => hC (hT i)) (hC hΘ) (Polynomial.derivative 𝓜.W))
    (w300543 (Φ := 𝔉) (w := 0) (x := 0) (.inl ()) (by simp))
  have hle := le_max_left (w507173 𝓜.W : ℤ) (w507173 (Polynomial.derivative 𝓜.W))
  have h4 := sub_mem (sub_mem (hm hle h1) (hm hle h2)) (hm (by simp) h3)
  refine hm ?_ ((w739323 𝔉 0).mul (neg_mem (hC w806057)) h4)
  simp only [w152042]
  push_cast
  omega

theorem w602805 (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {vb : S}
    (hvb : vb ∈ 𝔉.F 1) : w611731 𝓜 c T vb ∈ (w739323 𝔉 0).F (w152042 𝓜) := by
  have hm := w405972 w846735 (σ := Unit ⊕ Fin s) 0
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ (w739323 𝔉 0).F 1 :=
    fun v => hm zero_le_one (w300543 v (by simp))
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ (w739323 𝔉 0).F 1 :=
    w890533 0
  have hc' : ∀ g, (C ∘ c) g ∈ (w739323 𝔉 0).F 1 := fun g => hC (hc g)
  have h1 := w334239 _ hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) 𝓜.dl
  have h2 := w334239 _ hm hc' (fun i => hC (hT i)) 𝓜.dl
  refine hm ?_ ((w739323 𝔉 0).mul ((w739323 𝔉 0).mul (neg_mem (hC hvb)) (sub_mem h1 h2))
    (add_mem (hC hvb) (hX (.inl ()))))
  simp only [w152042]
  push_cast
  omega

theorem w803711 (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {Θ vb : S} {v : Φ → S}
    {ε : Fin s → S} {η η' : S} (hΘ : Θ ∈ 𝔉.F 1) (hvb : vb ∈ 𝔉.F 1) (w573381 : ∀ f, v f ∈ 𝔉.F 1)
    (hε : ∀ i, ε i ∈ 𝔉.F 0) (hη : η ∈ 𝔉.F 0) (w018422 : η' ∈ 𝔉.F 0) (f : Φ) :
    w687699 𝓜 c T Θ vb v ε η η' f ∈ 𝔉.F (1 + (w507173 (𝓜.el f) + 1)) := by
  have h1 := w064470 𝔉 w846735 hc (fun i => add_mem (hT i) (w846735 zero_le_one (hε i)))
    (add_mem hΘ (w846735 zero_le_one hη)) (𝓜.el f)
  have h2 := 𝔉.mul h1 (add_mem hvb (w846735 zero_le_one w018422))
  have h3 := 𝔉.mul (w064470 𝔉 w846735 hc hT hΘ (𝓜.el f)) hvb
  exact 𝔉.mul (w573381 _) (sub_mem h2 h3)

end w353121

theorem w142212 (I : Ideal S) (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S)
    {ε : Fin s → S} {η η' : S} (hε : ∀ i, ε i ∈ I) (hη : η ∈ I) (w018422 : η' ∈ I) (f : Φ) :
    w687699 𝓜 c T Θ vb v ε η η' f ∈ I := by
  have h := w339912 I c (x := fun i => T i + ε i) (x' := T) (Θ := Θ + η) (w223361 := Θ)
    (fun i => by simpa using hε i) (by simpa using hη) (𝓜.el f)
  have : w687699 𝓜 c T Θ vb v ε η η' f = v (𝓜.inv f) *
      ((w678977 c (fun i => T i + ε i) (Θ + η) (𝓜.el f) -
          w678977 c T Θ (𝓜.el f)) * (vb + η') +
        w678977 c T Θ (𝓜.el f) * η') := by
    rw [w687699]; ring
  rw [this]
  exact I.mul_mem_left _ (add_mem (I.mul_mem_right _ h) (I.mul_mem_left _ w018422))

variable {S' : Type} [CommRing S']

theorem w594404 (g : S →+* S') (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S)
    (η η' : S) (f : Φ) : g (w687699 𝓜 c T Θ vb v ε η η' f) =
      w687699 𝓜 (g ∘ c) (g ∘ T) (g Θ) (g vb) (g ∘ v) (g ∘ ε) (g η) (g η') f := by
  simp only [w687699, map_mul, map_sub, map_add, w417466, Function.comp_def]

theorem w681130 (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (Θ w341183 : S) :
    eval₂Hom g y (w146661 𝓜 c T Θ w341183) =
      -g w341183 * (w678977 (g ∘ c) (fun i => g (T i) + y (.inr i)) (g Θ + y (.inl ())) 𝓜.W -
        w678977 (g ∘ c) (g ∘ T) (g Θ) 𝓜.W -
        w678977 (g ∘ c) (g ∘ T) (g Θ) (Polynomial.derivative 𝓜.W) * y (.inl ())) := by
  simp only [w146661, map_mul, map_neg, map_sub, map_add, w417466,
    Function.comp_def, eval₂Hom_C, eval₂Hom_X']

theorem w120290 (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (vb : S) :
    eval₂Hom g y (w611731 𝓜 c T vb) =
      -g vb * (w002467 (g ∘ c)
          (fun i => g (T i) + y (.inr i)) 𝓜.dl - w002467 (g ∘ c) (g ∘ T) 𝓜.dl) *
        (g vb + y (.inl ())) := by
  simp only [w611731, map_mul, map_neg, map_sub, map_add, w377777, Function.comp_def,
    eval₂Hom_C, eval₂Hom_X']

end equations

section point
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : w759676.w972680 γ s Φ B)

theorem w170551 {A : Type} [CommRing A] [CharP A p] (m : ℕ)
    {c : γ → WittVector p A} {T ε : Fin s → WittVector p A} {Θ η η' : WittVector p A}
    {v : Φ → WittVector p A} (b e : Φ) (hP : w320435 𝓜 c T Θ v)
    (hinv : ∀ f, v f * v (𝓜.inv f) = 1) (hb : v b * w002467 c T 𝓜.dl = 1)
    (he : v e * w678977 c T Θ (Polynomial.derivative 𝓜.W) = 1)
    (w277446 : ∀ i, IsNilpotent ((ε i).coeff 0)) (w428883 : IsNilpotent (η.coeff 0))
    (hη : WittVector.truncate (m + 1) η = WittVector.truncate (m + 1)
      (-v e * (w678977 c
          (fun i => T i + ε i) (Θ + η) 𝓜.W - w678977 c T Θ 𝓜.W -
        w678977 c T Θ (Polynomial.derivative 𝓜.W) * η)))
    (w018422 : WittVector.truncate (m + 1) η' = WittVector.truncate (m + 1)
      (-v b * (w002467 c
          (fun i => T i + ε i) 𝓜.dl - w002467 c T 𝓜.dl) * (v b + η'))) :
    ∃ (w223361 : WittVector p A) (v' : Φ → WittVector p A), w320435 𝓜 c (T + ε) w223361 v' ∧
      ∀ f, w759676.w931022 (m + 1) (v' f) (v f * (1 + w687699 𝓜 c T Θ (v b) v ε η η' f)) := by
  set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
  set x : Fin s → WittVector p A := fun i => T i + ε i with hx
  have cc : ∀ w : WittVector p A, WittVector.constantCoeff w = w.coeff 0 := fun _ => rfl
  have h0 : ∀ i, WittVector.constantCoeff (x i) - WittVector.constantCoeff (T i) ∈
      nilradical A := fun i => by
    rw [hx, map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 (w277446 i)
  have w423507 : WittVector.constantCoeff (Θ + η) - WittVector.constantCoeff Θ ∈ nilradical A := by
    rw [map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 w428883
  have w487927 : IsUnit (WittVector.constantCoeff (w002467 c x 𝓜.dl)) := by
    have h := w409913 (nilradical A) (WittVector.constantCoeff ∘ c)
      (x := WittVector.constantCoeff ∘ x) (x' := WittVector.constantCoeff ∘ T) h0 𝓜.dl
    rw [← w377777, ← w377777] at h
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute
      (hP.1.map WittVector.constantCoeff) (Commute.all _ _)
    rwa [add_sub_cancel] at this
  have hD : w759676.w931022 (m + 1)
      ((Polynomial.C (w002467 c x 𝓜.dl) * Polynomial.X - 1).eval (v b + η')) 0 := by
    rw [w572502]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, map_sub, map_mul, map_one, map_zero, map_add]
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hb'
    simp only [map_mul, map_neg, map_sub, map_add] at w018422
    linear_combination (tr (w002467 c T 𝓜.dl)) * w018422 +
      (1 - (tr (w002467 c x 𝓜.dl) - tr (w002467 c T 𝓜.dl)) * (tr (v b) + tr η')) * hb'
  have w575570 : IsUnit (((Polynomial.derivative
      (Polynomial.C (w002467 c x 𝓜.dl) * Polynomial.X - 1)).eval (v b + η')).coeff 0) := by
    simpa using w487927
  obtain ⟨d, hd, w644369⟩ := w799978 p A (m + 1) _ _ (Nat.succ_pos m) hD w575570
  have w110546 : w002467 c x 𝓜.dl * d = 1 := by simpa [sub_eq_zero] using hd
  have hW : w759676.w931022 (m + 1) ((𝓜.W.map (w002467 c x)).eval (Θ + η)) 0 := by
    rw [w572502, Polynomial.eval_map, map_zero]
    change tr (w678977 c x (Θ + η) 𝓜.W) = 0
    have w547309 := congrArg tr hP.2.1
    have w681963 := congrArg tr he
    simp only [map_mul, map_one, map_zero] at w547309 w681963
    simp only [map_mul, map_neg, map_sub] at hη
    linear_combination (tr (w678977 c T Θ (Polynomial.derivative 𝓜.W))) * hη -
      (tr (w678977 c x (Θ + η) 𝓜.W)) * w681963 +
      (tr (v e) * tr (w678977 c T Θ (Polynomial.derivative 𝓜.W))) * w547309 +
      (tr (w678977 c T Θ (Polynomial.derivative 𝓜.W)) * tr η) * w681963
  have w527015 :
      IsUnit (((Polynomial.derivative (𝓜.W.map (w002467 c x))).eval (Θ + η)).coeff 0) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    change IsUnit (WittVector.constantCoeff
      (w678977 c x (Θ + η) (Polynomial.derivative 𝓜.W)))
    have h := w339912 (nilradical A) (WittVector.constantCoeff ∘ c)
      (x := WittVector.constantCoeff ∘ x) (x' := WittVector.constantCoeff ∘ T) h0 w423507
      (Polynomial.derivative 𝓜.W)
    rw [← w417466, ← w417466] at h
    have hu := IsUnit.of_mul_eq_one_right (v e) he
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hu.map WittVector.constantCoeff)
      (Commute.all _ _)
    rwa [add_sub_cancel] at this
  obtain ⟨w223361, w755122, w290945⟩ := w799978 p A (m + 1) _ _ (Nat.succ_pos m) hW w527015
  rw [Polynomial.eval_map] at w755122
  refine ⟨w223361, fun f => d * w678977 c x w223361 (𝓜.el f),
    ⟨IsUnit.of_mul_eq_one d w110546, w755122, fun f => ?_⟩, fun f => ?_⟩
  · change w002467 c x 𝓜.dl * (d * w678977 c x w223361 (𝓜.el f)) =
      w678977 c x w223361 (𝓜.el f)
    rw [← mul_assoc, w110546, one_mul]
  · rw [w572502] at w644369 w290945 ⊢
    have w298783 : tr (w678977 c x w223361 (𝓜.el f)) =
        tr (w678977 c x (Θ + η) (𝓜.el f)) := by
      rw [w417466, w417466, w290945]
    have hinv' := congrArg tr (hinv f)
    have hPf := congrArg tr (hP.2.2 f)
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hinv' hPf hb'
    rw [map_mul, w644369, w298783]
    simp only [w687699, ← hx, map_mul, map_add, map_sub, map_one]
    linear_combination (-(tr (w678977 c x (Θ + η) (𝓜.el f)) * (tr (v b) + tr η')) +
      tr (w678977 c T Θ (𝓜.el f)) * tr (v b)) * hinv' + (-tr (v b)) * hPf +
      tr (v f) * hb'

end point

end w403962.w957938
