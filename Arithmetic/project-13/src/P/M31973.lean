import P.M10357

section

noncomputable section
namespace w439130.V.v621234.w170170
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V w439130.V.v756704
open w439130.w966260.Core (v827334 w647678)
open w439130.w966260.v542217 (w007973 v483322)

section w270899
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

end w270899

def w739323 {σ A : Type} [CommRing A] (𝔉 : w548559.w560912 A) (w : σ → ℕ) (k : ℤ) :
    w548559.w560912 (MvPolynomial σ A) where
  F x := { carrier := {P | ∀ a, P.coeff a ∈ 𝔉.F (x + k * Finsupp.weight w a)}
           zero_mem' := fun a => by simp
           add_mem' := fun hP hQ a => by simpa using add_mem (hP a) (hQ a)
           neg_mem' := fun hP a => by rw [coeff_neg]; exact neg_mem (hP a) }
  one := by
    intro a
    classical
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using 𝔉.one
    · exact zero_mem _
  mul := by
    intro x y P Q hP hQ a
    classical
    rw [coeff_mul]
    refine sum_mem fun b hb => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have := 𝔉.mul (hP b.1) (hQ b.2)
    convert this using 2
    rw [← hb, map_add]; push_cast; ring

theorem w405972 {σ A : Type} [CommRing A] {𝔉 : w548559.w560912 A} (w846735 : Monotone 𝔉.F) (w : σ → ℕ)
    (k : ℤ) :
    Monotone (w739323 𝔉 w k).F := fun _ _ h _ hP a => w846735 (by linarith) (hP a)

def w507173 {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  a.support.sup fun k => (a.coeff k).totalDegree + k

section Eval
variable {γ ι B : Type} [CommRing B]

theorem w334239 (𝔉 : w548559.w560912 B) (w846735 : Monotone 𝔉.F) {c : γ → B} {x : ι → B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    w021680 c x Q ∈ 𝔉.F Q.totalDegree := by
  rw [w021680, coe_eval₂Hom, eval₂_eq]
  refine sum_mem fun a ha => ?_
  have w573381 : ∀ v, Sum.elim c x v ∈ 𝔉.F 1 := fun v => by cases v <;> simp [hc, hx]
  have h1 : (∏ i ∈ a.support, Sum.elim c x i ^ a i) ∈ 𝔉.F (∑ i ∈ a.support, (a i : ℤ)) :=
    w548559.w560912.v227210 𝔉 fun i _ => by simpa using w548559.w560912.pow 𝔉 (w573381 i) (a i)
  have h2 := 𝔉.mul (w548559.w560912.v456241 𝔉 (Q.coeff a)) h1
  refine w846735 ?_ (by simpa using h2)
  have := le_totalDegree ha
  rw [Finsupp.sum] at this
  exact_mod_cast this

theorem w064470 (𝔉 : w548559.w560912 B) (w846735 : Monotone 𝔉.F) {c : γ → B} {x : ι → B} {Θ : B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (hΘ : Θ ∈ 𝔉.F 1)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w930919 c x Θ a ∈ 𝔉.F (w507173 a) := by
  rw [w930919, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun k hk => ?_
  have h := 𝔉.mul (w334239 𝔉 w846735 hc hx (a.coeff k)) (by simpa using w548559.w560912.pow 𝔉 hΘ k)
  refine w846735 ?_ h
  have : (a.coeff k).totalDegree + k ≤ w507173 a :=
    Finset.le_sup (f := fun k => (a.coeff k).totalDegree + k) hk
  exact_mod_cast this

variable {B' : Type} [CommRing B']

theorem w377777 (g : B →+* B') (c : γ → B) (x : ι → B) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    g (w021680 c x Q) = w021680 (g ∘ c) (g ∘ x) Q := by
  show (g.comp (eval₂Hom (Int.castRingHom B) (Sum.elim c x))) Q = _
  rw [comp_eval₂Hom, RingHom.ext_int (g.comp (Int.castRingHom B)) (Int.castRingHom B')]
  have : (fun i => g (Sum.elim c x i)) = Sum.elim (g ∘ c) (g ∘ x) := funext fun i => by
    cases i <;> rfl
  rw [this]; rfl

theorem w417466 (g : B →+* B') (c : γ → B) (x : ι → B) (Θ : B)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    g (w930919 c x Θ a) = w930919 (g ∘ c) (g ∘ x) (g Θ) a := by
  rw [w930919, Polynomial.hom_eval₂, w930919]
  congr 1
  exact RingHom.ext fun Q => w377777 g c x Q

theorem w339912 (I : Ideal B) (c : γ → B) {x x' : ι → B} {Θ w223361 : B}
    (hx : ∀ i, x i - x' i ∈ I)
    (hΘ : Θ - w223361 ∈ I) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
        w930919 c x Θ a - w930919 c x' w223361 a ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, w417466, w417466, h1, Ideal.Quotient.eq.2 hΘ]

end Eval

section Weights
variable {p : ℕ} [Fact p.Prime]

def w724118 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : v973332 dep) : ℕ := p ^ v.1.2

theorem w657401 {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (J : v174850 fun _ : κ => n) :
    ∑ k, w731930 p J k = Finsupp.weight (w724118 p) J := by
  induction J using Finsupp.induction_linear with
  | zero => simp [w731930]
  | add a b ha hb => simp only [w731930, map_add, Finset.sum_add_distrib] at ha hb ⊢; rw [ha, hb]
  | single v k => simp [w731930, w724118, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem w615456 {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (J : v174850 fun _ : ι => n) :
    v957260 p 1 J * (p : ℝ) ^ n = (Finsupp.weight (w724118 p) J : ℝ) * p := by
  have h := w965482 (p := p) (dep := fun _ : ι => n) (n := n) (fun _ => le_rfl) Finset.univ J
  have h1 : w502878 (Finset.univ : Finset ι) = 1 := funext fun l => by simp [w502878]
  have h2 : w544844 p n (Finset.univ : Finset ι) = (w724118 p : v973332 (fun _ : ι => n) → ℕ) :=
    funext fun v => by simp [w544844, w724118]
  rw [h1, h2] at h
  linarith

end Weights

section Ideals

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

variable {ν κ A : Type} [CommRing A] [Fintype ν]

theorem w888958 (k : κ) : (X (.inr k) : MvPolynomial (ν ⊕ κ) A) ∈ w844393 ν κ A := by
  intro a ha
  classical
  rw [mem_support_iff, coeff_X'] at ha
  split_ifs at ha with h
  · subst h; exact .inl ⟨k, by simp⟩
  · exact absurd rfl ha

theorem w060716 (u : ν) : (X (.inl u) : MvPolynomial (ν ⊕ κ) A) ^ 2 ∈ w844393 ν
    κ A := by
  intro a ha
  classical
  rw [X_pow_eq_monomial, mem_support_iff, coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    refine .inr ?_
    calc 2 = (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl u) := by simp
      _ ≤ ∑ l, (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l) :=
        Finset.single_le_sum (f := fun l => (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  · exact absurd rfl ha

theorem w409913 {γ ι B : Type} [CommRing B] (I : Ideal B) (c : γ → B) {x x' : ι → B}
    (hx : ∀ i, x i - x' i ∈ I) (Q : MvPolynomial (γ ⊕ ι) ℤ) : w021680 c x Q - w021680 c x' Q ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, w377777, w377777, h1]

theorem w870448 {γ : Type} (u : ν) (c : γ → MvPolynomial (ν ⊕ κ) A) {ι : Type}
    (x : ι → MvPolynomial (ν ⊕ κ) A) (Θ : MvPolynomial (ν ⊕ κ) A)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w930919 c x (Θ + X (.inl u)) a - w930919 c x Θ a - w930919 c x Θ
        (Polynomial.derivative a) * X (.inl u) ∈
      w844393 ν κ A := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hy : (Ideal.Quotient.mk (w844393 ν κ A) (X (.inl u))) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact w060716 u
  rw [map_sub, map_sub, map_mul, w417466, w417466, w417466, map_add]
  simp only [w930919, ← Polynomial.eval_map]
  rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ hy, Polynomial.derivative_map]
  ring

def w087034 {R : Type} [CommRing R] (𝔉 : w548559.w560912 R) (htop : ∀ a, a ∈ 𝔉.F 0) (x : ℤ) : Ideal R where
  carrier := 𝔉.F x
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' := fun c a ha => by simpa using 𝔉.mul (htop c) ha

end Ideals

section w567799
variable {σ A : Type} [CommRing A] {𝔉 : w548559.w560912 A}

theorem w024321 (w : σ → ℕ) (k x : ℤ) (P : MvPolynomial σ A) :
    P ∈ (w739323 𝔉 w k).F x ↔ ∀ a, P.coeff a ∈ 𝔉.F (x + k * Finsupp.weight w a) := Iff.rfl

theorem w890533 (w : σ → ℕ) (k : ℤ) {z : A} {x : ℤ} (hz : z ∈ 𝔉.F x) :
    (C z : MvPolynomial σ A) ∈ (w739323 𝔉 w k).F x := by
  rw [w024321]
  intro a
  classical
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hz
  · exact zero_mem _

theorem w300543 (w846735 : Monotone 𝔉.F) (w : σ → ℕ) {k : ℤ} (hk : 0 ≤ k) (v : σ) :
    (X v : MvPolynomial σ A) ∈ (w739323 𝔉 w k).F 0 := by
  rw [w024321]
  intro a
  classical
  rw [coeff_X']
  split_ifs with h
  · exact w846735 (by rw [zero_add]; exact mul_nonneg hk (Nat.cast_nonneg _)) 𝔉.one
  · exact zero_mem _

end w567799

section w161533
variable {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B)

def w152042 : ℕ :=
  max (1 + max (w507173 𝓜.W) (w507173 (Polynomial.derivative 𝓜.W))) (2 + 𝓜.dl.totalDegree)

def w257417 [Fintype Φ] : ℕ :=
  Finset.univ.sup (fun f => w507173 (𝓜.el f)) + 2 + 2 * w152042 𝓜

variable {S : Type} [CommRing S]

def w146661 (c : γ → S) (T : Fin s → S) (Θ w341183 : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C w341183 * (w930919 (C ∘ c) (fun i => C (T i) + X (.inr i)) (C Θ + X (.inl ())) 𝓜.W -
    w930919 (C ∘ c) (C ∘ T) (C Θ) 𝓜.W - w930919 (C ∘ c) (C ∘ T) (C Θ)
        (Polynomial.derivative 𝓜.W) * X (.inl ()))

def w611731 (c : γ → S) (T : Fin s → S) (vb : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C vb * (w021680 (C ∘ c) (fun i => C (T i) + X (.inr i)) 𝓜.dl - w021680 (C ∘ c) (C ∘ T) 𝓜.dl) *
      (C vb + X (.inl ()))

def w687699 (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S) (f : Φ) : S :=
  v (𝓜.inv f) * (w930919 c (fun i => T i + ε i) (Θ + η) (𝓜.el f) * (vb + η') - w930919 c T Θ
      (𝓜.el f) * vb)

theorem w706544 (c : γ → S) (T : Fin s → S) (Θ w341183 : S) :
    w146661 𝓜 c T Θ w341183 ∈ w844393 Unit (Fin s) S := by
  have h1 := w339912 (w844393 Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i))
    (x' := C ∘ T) (Θ := C Θ + X (.inl ())) (w223361 := C Θ + X (.inl ()))
    (fun i => by simpa using w888958 (ν := Unit) (A := S) i) (by simp) 𝓜.W
  have h2 := w870448 (κ := Fin s) () (C ∘ c) (C ∘ T) (C Θ) 𝓜.W
  have := Ideal.mul_mem_left _ (-C w341183) (add_mem h1 h2)
  rw [w146661]
  convert this using 2
  ring

theorem w492902 (c : γ → S) (T : Fin s → S) (vb : S) :
    w611731 𝓜 c T vb ∈ w844393 Unit (Fin s) S := by
  have h := w409913 (w844393 Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i))
      (x' := C ∘ T)
    (fun i => by simpa using w888958 (ν := Unit) (A := S) i) 𝓜.dl
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h)

section w767491
variable (𝔉 : w548559.w560912 S) (w846735 : Monotone 𝔉.F) {c : γ → S} {T : Fin s → S}
  (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1)
include w846735 hc hT

theorem w850074 {Θ w341183 : S} (hΘ : Θ ∈ 𝔉.F 1) (w806057 : w341183 ∈ 𝔉.F 1) :
    w146661 𝓜 c T Θ w341183 ∈ (w739323 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (w152042 𝓜) := by
  set 𝔊 := w739323 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := w405972 w846735 _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (w300543 w846735 _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
      fun h => w890533 _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := w064470 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i)))
      (add_mem (hC hΘ) (hX (.inl ()))) 𝓜.W
  have h2 := w064470 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) 𝓜.W
  have h3 := 𝔊.mul (w064470 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) (Polynomial.derivative 𝓜.W))
    (w300543 w846735 _ le_rfl (.inl ()))
  have h4 := sub_mem (sub_mem (hm (le_max_left (w507173 𝓜.W : ℤ)
      (w507173 (Polynomial.derivative 𝓜.W))) h1)
    (hm (le_max_left (w507173 𝓜.W : ℤ) (w507173 (Polynomial.derivative 𝓜.W))) h2))
    (hm (by simp) h3)
  have h5 := 𝔊.mul (neg_mem (hC w806057)) h4
  rw [w146661]
  refine hm ?_ h5
  simp only [w152042]; push_cast; omega

theorem w602805 {vb : S} (hvb : vb ∈ 𝔉.F 1) :
    w611731 𝓜 c T vb ∈ (w739323 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (w152042 𝓜) := by
  set 𝔊 := w739323 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := w405972 w846735 _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (w300543 w846735 _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
      fun h => w890533 _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := w334239 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) 𝓜.dl
  have h2 := w334239 𝔊 hm hc' (fun i => hC (hT i)) 𝓜.dl
  have h5 := 𝔊.mul (𝔊.mul (neg_mem (hC hvb)) (sub_mem h1 h2)) (add_mem (hC hvb) (hX (.inl ())))
  rw [w611731]
  refine hm ?_ h5
  simp only [w152042]; push_cast; omega

theorem w803711 {Θ vb : S} {v : Φ → S} {ε : Fin s → S} {η η' : S} (hΘ : Θ ∈ 𝔉.F 1)
    (hvb : vb ∈ 𝔉.F 1)
    (w573381 : ∀ f, v f ∈ 𝔉.F 1) (hε : ∀ i, ε i ∈ 𝔉.F 0) (hη : η ∈ 𝔉.F 0) (w018422 : η' ∈ 𝔉.F 0) (f : Φ) :
    w687699 𝓜 c T Θ vb v ε η η' f ∈ 𝔉.F (1 + (w507173 (𝓜.el f) + 1)) := by
  have h1 := w064470 𝔉 w846735 hc (fun i => add_mem (hT i) (w846735 zero_le_one (hε i)))
    (add_mem hΘ (w846735 zero_le_one hη)) (𝓜.el f)
  have h2 := 𝔉.mul h1 (add_mem hvb (w846735 zero_le_one w018422))
  have h3 := 𝔉.mul (w064470 𝔉 w846735 hc hT hΘ (𝓜.el f)) hvb
  exact 𝔉.mul (w573381 _) (sub_mem h2 h3)

end w767491

theorem w142212 (I : Ideal S) (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S)
    {ε : Fin s → S} {η η' : S}
    (hε : ∀ i, ε i ∈ I) (hη : η ∈ I) (w018422 : η' ∈ I) (f : Φ) : w687699 𝓜 c T Θ vb v ε η η' f ∈ I := by
  have hX := w339912 I c (x := fun i => T i + ε i) (x' := T) (Θ := Θ + η) (w223361 := Θ)
    (fun i => by simpa using hε i) (by simpa using hη) (𝓜.el f)
  have : w687699 𝓜 c T Θ vb v ε η η' f = v (𝓜.inv f) *
      ((w930919 c (fun i => T i + ε i) (Θ + η) (𝓜.el f) -
      w930919 c T Θ (𝓜.el f)) * (vb + η') + w930919 c T Θ (𝓜.el f) * η') := by rw [w687699]; ring
  rw [this]
  exact I.mul_mem_left _ (add_mem (I.mul_mem_right _ hX) (I.mul_mem_left _ w018422))

variable {S' : Type} [CommRing S']

theorem w594404 (g : S →+* S') (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S)
    (η η' : S)
    (f : Φ) : g (w687699 𝓜 c T Θ vb v ε η η' f) =
      w687699 𝓜 (g ∘ c) (g ∘ T) (g Θ) (g vb) (g ∘ v) (g ∘ ε) (g η) (g η') f := by
  simp only [w687699, map_mul, map_sub, map_add, w417466, Function.comp_def]

theorem w681130 (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (Θ w341183 : S) :
    eval₂Hom g y (w146661 𝓜 c T Θ w341183) =
        -g w341183 * (w930919 (g ∘ c) (fun i => g (T i) + y (.inr i))
      (g Θ + y (.inl ())) 𝓜.W - w930919 (g ∘ c) (g ∘ T) (g Θ) 𝓜.W -
      w930919 (g ∘ c) (g ∘ T) (g Θ) (Polynomial.derivative 𝓜.W) * y (.inl ())) := by
  simp only [w146661, map_mul, map_neg, map_sub, map_add, w417466, Function.comp_def,
      eval₂Hom_C,
    eval₂Hom_X']

theorem w120290 (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (vb : S) :
    eval₂Hom g y (w611731 𝓜 c T vb) =
        -g vb * (w021680 (g ∘ c) (fun i => g (T i) + y (.inr i)) 𝓜.dl -
      w021680 (g ∘ c) (g ∘ T) 𝓜.dl) * (g vb + y (.inl ())) := by
  simp only [w611731, map_mul, map_neg, map_sub, map_add, w377777, Function.comp_def,
      eval₂Hom_C,
    eval₂Hom_X']

end w161533

section Point
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B)

theorem w572502 {A : Type} [CommRing A] (m : ℕ) (a b : WittVector p A) :
    w647678 (m + 1) a b ↔ WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b := by
  rw [w548559.w763967]
  exact ⟨fun h j hj => h j (Nat.lt_succ_of_le hj), fun h j hj => h j (Nat.le_of_lt_succ hj)⟩

theorem w123400 (lift : w567295) {A : Type} [CommRing A] [CharP A p] (m : ℕ)
    {c : γ → WittVector p A}
    {T ε : Fin s → WittVector p A} {Θ η η' : WittVector p A} {v : Φ → WittVector p A} (b e : Φ)
    (hP : w884527 𝓜 c T Θ v) (hinv : ∀ f, v f * v (𝓜.inv f) = 1) (hb : v b * w021680 c T 𝓜.dl = 1)
    (he : v e * w930919 c T Θ (Polynomial.derivative 𝓜.W) = 1)
    (w277446 : ∀ i, IsNilpotent ((ε i).coeff 0)) (w428883 : IsNilpotent (η.coeff 0))
    (hη : WittVector.truncate (m + 1) η =
        WittVector.truncate (m + 1) (-v e * (w930919 c (fun i => T i + ε i)
      (Θ + η) 𝓜.W - w930919 c T Θ 𝓜.W - w930919 c T Θ (Polynomial.derivative 𝓜.W) * η)))
    (w018422 : WittVector.truncate (m + 1) η' = WittVector.truncate (m + 1)
      (-v b * (w021680 c (fun i => T i + ε i) 𝓜.dl - w021680 c T 𝓜.dl) * (v b + η'))) :
    ∃ (w223361 : WittVector p A) (v' : Φ → WittVector p A), w884527 𝓜 c (T + ε) w223361 v' ∧
      ∀ f, w647678 (m + 1) (v' f) (v f * (1 + w687699 𝓜 c T Θ (v b) v ε η η' f)) := by
  set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
  set x : Fin s → WittVector p A := fun i => T i + ε i with hx
  have cc : ∀ w : WittVector p A, WittVector.constantCoeff w = w.coeff 0 := fun _ => rfl
  have h0 : ∀ i, WittVector.constantCoeff (x i) - WittVector.constantCoeff (T i) ∈ nilradical A :=
      fun i => by
    rw [hx, map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 (w277446 i)
  have w423507 : WittVector.constantCoeff (Θ + η) - WittVector.constantCoeff Θ ∈ nilradical A := by
    rw [map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 w428883
  have w487927 : IsUnit (WittVector.constantCoeff (w021680 c x 𝓜.dl)) := by
    have h := w409913 (nilradical A) (WittVector.constantCoeff ∘ c)
        (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 𝓜.dl
    rw [← w377777, ← w377777] at h
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hP.1.map WittVector.constantCoeff)
        (Commute.all _ _)
    rwa [add_sub_cancel] at this
  have hD : w647678 (m + 1) ((Polynomial.C (w021680 c x 𝓜.dl) * Polynomial.X - 1).eval
      (v b + η')) 0 := by
    rw [w572502]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, map_sub, map_mul, map_one, map_zero, map_add]
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hb'
    simp only [map_mul, map_neg, map_sub, map_add] at w018422
    linear_combination (tr (w021680 c T 𝓜.dl)) * w018422 +
      (1 - (tr (w021680 c x 𝓜.dl) - tr (w021680 c T 𝓜.dl)) * (tr (v b) + tr η')) * hb'
  have w575570 : IsUnit (((Polynomial.derivative
      (Polynomial.C (w021680 c x 𝓜.dl) * Polynomial.X - 1)).eval
      (v b + η')).coeff 0) := by
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul,
      Polynomial.derivative_X, mul_one, zero_add, Polynomial.derivative_one, sub_zero,
          Polynomial.eval_C]
    exact w487927
  obtain ⟨d, hd, w644369⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hD w575570
  have w110546 : w021680 c x 𝓜.dl * d = 1 := by
    simpa [sub_eq_zero] using hd
  have hW : w647678 (m + 1) ((𝓜.W.map (w021680 c x)).eval (Θ + η)) 0 := by
    rw [w572502, Polynomial.eval_map, map_zero]
    change tr (w930919 c x (Θ + η) 𝓜.W) = 0
    have w547309 := congrArg tr hP.2.1
    have w681963 := congrArg tr he
    simp only [map_mul, map_one, map_zero] at w547309 w681963
    simp only [map_mul, map_neg, map_sub] at hη
    linear_combination (tr (w930919 c T Θ (Polynomial.derivative 𝓜.W))) * hη -
      (tr (w930919 c x (Θ + η) 𝓜.W)) * w681963 +
      (tr (v e) * tr (w930919 c T Θ (Polynomial.derivative 𝓜.W))) * w547309 +
      (tr (w930919 c T Θ (Polynomial.derivative 𝓜.W)) * tr η) * w681963
  have w527015 : IsUnit (((Polynomial.derivative (𝓜.W.map (w021680 c x))).eval (Θ + η)).coeff 0) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    change IsUnit (WittVector.constantCoeff (w930919 c x (Θ + η) (Polynomial.derivative 𝓜.W)))
    have h := w339912 (nilradical A) (WittVector.constantCoeff ∘ c)
        (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 w423507 (Polynomial.derivative 𝓜.W)
    rw [← w417466, ← w417466] at h
    have hu : IsUnit (w930919 c T Θ (Polynomial.derivative 𝓜.W)) :=
        IsUnit.of_mul_eq_one_right (v e) he
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hu.map WittVector.constantCoeff)
        (Commute.all _ _)
    rwa [add_sub_cancel] at this
  obtain ⟨w223361, w755122, w290945⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hW w527015
  rw [Polynomial.eval_map] at w755122
  refine ⟨w223361, fun f => d * w930919 c x w223361 (𝓜.el f), ⟨IsUnit.of_mul_eq_one d w110546, w755122, fun f => ?_⟩,
      fun f => ?_⟩
  · change w021680 c x 𝓜.dl * (d * w930919 c x w223361 (𝓜.el f)) = w930919 c x w223361 (𝓜.el f)
    rw [← mul_assoc, w110546, one_mul]
  · rw [w572502] at w644369 w290945 ⊢
    have w298783 : tr (w930919 c x w223361 (𝓜.el f)) = tr (w930919 c x (Θ + η) (𝓜.el f)) := by
      rw [w417466, w417466, w290945]
    have hinv' := congrArg tr (hinv f)
    have hPf := congrArg tr (hP.2.2 f)
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hinv' hPf hb'
    rw [map_mul, w644369, w298783]
    simp only [w687699, ← hx, map_mul, map_add, map_sub, map_one]
    linear_combination (-(tr (w930919 c x (Θ + η) (𝓜.el f)) * (tr (v b) + tr η')) +
      tr (w930919 c T Θ (𝓜.el f)) * tr (v b)) * hinv' + (-tr (v b)) * hPf + tr (v f) * hb'

end Point

section Weight
variable {p : ℕ} [Fact p.Prime]

def w092275 (p : ℕ) (S : Type) [CommRing S] (κ : Type) (n : ℕ) : w548559.w560912 (v129527 S fun _ : κ => n) :=
  w548559.w178168 S fun v => -(w724118 p v : ℤ)

theorem w235771 {S κ : Type} [CommRing S] {n : ℕ} (P : v129527 S fun _ : κ => n) :
    P ∈ (w092275 p S κ n).F 0 := by
  have := (w548559.w978790 (R := S) (w := w724118 p) (s := 0) (P := P)).2 fun a _ =>
      Nat.zero_le _
  simpa [w092275] using this

theorem w574279 {S κ : Type} [CommRing S] [Fintype κ] [DecidableEq κ] {m j : ℕ}
    {P : v129527 S fun _ : κ => m + 1} (h : P ∈ w360719 p (fun _ : κ => m + 1) S 1 ((p : ℝ) ^ j / p ^ m)) :
    P ∈ (w092275 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have hw : w548559.w423888 (w724118 p) (p ^ j) P := fun a ha => by
    have h1 : (p : ℝ) ^ j / p ^ m ≤ v957260 p 1 a :=
        ((mem_restrictSupport_iff _).1 h) (Finset.mem_coe.2 ha)
    have h2 := w615456 (p := p) a
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have key : (p : ℝ) ^ j / p ^ m * p ^ (m + 1) = p ^ j * p := by field_simp; ring
    have h3 : (p : ℝ) ^ j * p ≤ (Finsupp.weight (w724118 p) a : ℝ) * p := by
      rw [← key, ← h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    exact_mod_cast le_of_mul_le_mul_right h3 hp
  have := (w548559.w978790 (R := S) (w := w724118 p) (s := p ^ j)).2 hw
  simpa [w092275] using this

theorem w345947 {S κ : Type} [CommRing S] {m j : ℕ} (i : κ) (hj : j ≤ m) :
    (w317477 p (fun _ : κ => m + 1) S i).coeff j ∈ (w092275 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have h : (w317477 p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [w317477, hj]
  rw [h]
  have := w548559.w901833 (R := S) (fun v : v973332 (fun _ : κ => m + 1) => -(w724118 p v : ℤ))
      ⟨(i, j), Nat.lt_succ_of_le hj⟩
  simpa [w724118, w092275] using this

theorem w078448 {S A κ : Type} [CommRing S] [CommRing A] {m : ℕ} (g : S →+* A)
    (ε : κ → WittVector p A) (i : κ) :
    WittVector.truncate (m + 1) (WittVector.map
        (eval₂Hom g fun x : v973332 (fun _ : κ => m + 1) => (ε x.1.1).coeff x.1.2)
      (w317477 p (fun _ : κ => m + 1) S i)) = WittVector.truncate (m + 1) (ε i) := by
  refine w548559.w763967.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  have h : (w317477 p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [w317477, hj]
  rw [h]
  exact eval₂Hom_X' _ _ _

theorem w547684 {A κ K : Type} [CommRing A] [Field K] [Algebra K A] [Fintype κ]
    [DecidableEq κ]
    {m t : ℕ} (ε : w300491 p κ A) (hε : ∀ J : v174850 fun _ : κ => m + 1, (t : ℝ) ≤ v957260 p 1 J →
        ev K _ ε (monomial J 1) = 0)
    (x : v973332 (fun _ : κ => m + 1)) : IsNilpotent ((ε x.1.1).coeff x.1.2) := by
  refine ⟨t * p ^ (m + 1), ?_⟩
  have w795580 : (t : ℝ) ≤ v957260 p 1 (Finsupp.single x (t * p ^ (m + 1))) := by
    have h2 := w615456 (p := p) (Finsupp.single x (t * p ^ (m + 1)))
    have hw : Finsupp.weight (w724118 p) (Finsupp.single x (t * p ^ (m + 1))) =
        t * p ^ (m + 1) * p ^ x.1.2 := by
      rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [w724118, smul_eq_mul]
    rw [hw] at h2
    push_cast at h2
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := by positivity
    have w714195 : v957260 p 1 (Finsupp.single x (t * p ^ (m + 1))) = t * ((p : ℝ) ^ x.1.2 * p) := by
      apply mul_right_cancel₀ hpn.ne'
      rw [h2]; ring
    rw [w714195]
    exact le_mul_of_one_le_right (Nat.cast_nonneg t)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1) hp1)
  have h0 := hε _ w795580
  simp only [ev, aeval_monomial, map_one, one_mul] at h0
  rwa [Finsupp.prod_single_index (by simp)] at h0

end Weight

end w439130.V.v621234.w170170
