import P.M54303
import P.M38499
import P.M76977
import P.M14500
section

noncomputable section
namespace w403962.w560503
open w357961 w357961.w560388.w846893 MvPolynomial

variable {p : ℕ} [Fact p.Prime]
section w225906
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

omit [Fact p.Prime] in
theorem w412098 (ω : ι → ℝ) (a : v174850 dep) :
    v957260 p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * w269440 p v) := by
  rw [v957260, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ => by rw [nsmul_eq_mul]

theorem w955907 (ω : ι → ℝ) : (1 : v129527 K dep) ∈ w271546 p dep K ω 0 := by
  simpa using w539713 (Submodule.zero_mem (w271546 p dep K ω 0)) 0

theorem w688939 {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω
    γ) :
    Q ∈ w271546 p dep K ω γ' :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans hγ

theorem w195122 (ω : ι → ℝ) {σ : Type} (s : Finset σ) (f : σ → v129527 K dep) (e : σ →
    ℕ) (β : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ w271546 p dep K ω (β v)) : ∏ v ∈ s, f v ^ e v ∈ w271546 p dep K ω (∑ v ∈ s, e v *
        β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w955907 (p := p) (K := K) (dep := dep) ω
  | insert v s w573381 ih =>
    rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
    exact w294710 (w539713 (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

theorem w136639 {ι' : Type} {w103486 : ι' → ℕ} (ω : ι' → ℝ) (W : ι → ℝ) (z : w300491 p ι (v129527 K
    w103486))
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ w271546 p w103486 K ω (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^
        (dep l))))
    {Q : v129527 K dep} {γ : ℝ} (hQ : Q ∈ w271546 p dep K W γ) : ev K dep z Q ∈ w271546 p w103486 K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (w688939 ?_ (w195122 ω a.support _ a
    (fun v => W v.1.1 * w269440 p v) fun v _ => hz v.1.1 v.1.2 v.2))
  rw [← w412098]
  exact w606670.1 hQ a ha

theorem w973251 {ι' : Type} {w103486 : ι' → ℕ} (ω : ι' → ℝ) (W : ι → ℝ) (S : Set ι)
    (z : w300491 p ι (v129527 K w103486))
    (hz : ∀ l ∈ S, ∀ j < dep l, (z l).coeff j ∈ w271546 p w103486 K ω (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ)
        ^ (dep l))))
    {Q : v129527 K dep} {γ : ℝ} (hQ : Q ∈ w271546 p dep K W γ) (hS : ∀ a ∈ Q.support, ∀ v ∈ a.support, v.1.1
        ∈ S) :
    ev K dep z Q ∈ w271546 p w103486 K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (w688939 ?_ (w195122 ω a.support _ a
    (fun v => W v.1.1 * w269440 p v) fun v w573381 => hz v.1.1 (hS a ha v w573381) v.1.2 v.2))
  rw [← w412098]
  exact w606670.1 hQ a ha

omit [Fact p.Prime] in
theorem w913505 (ω : ι → ℝ) (W : ℝ) (a : v174850 dep)
    (h : ∀ v ∈ a.support, ω v.1.1 = W) :
    v957260 p ω a = W * v957260 p 1 a := by
  rw [w412098, w412098, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v w573381 => by rw [h v w573381, Pi.one_apply]; ring

theorem w744031 {ω : ι → ℝ} {γ : ℝ} {Q : v129527 K dep} (hQ : Q ∈ w548977 p dep K ω
    γ) : Q ∈ w271546 p dep K ω γ :=
  w606670.2 fun a ha => (w423200.1 hQ a ha).le

end w225906

section w849280
variable (N q d t u : ℕ)

theorem w013430 : w851471 N q d t * w391680 N q d t = d * ((w907265 N q t + 1) * w376178 N q d t + w391680 N q d
    t) := by
  unfold w851471 w376178; ring

theorem w822562 {d : ℕ} (hd : 1 ≤ d) : 1 ≤ w851471 N q d t := by
  unfold w851471
  simpa using Nat.mul_le_mul hd (Nat.le_add_left 1 ((w907265 N q t + 1) * N * (w852908 N q t + w786239 N q)))

theorem w191006 : 4 + 4 * d * N ≤ w391680 N q d t := by
  have hs : 1 ≤ w852908 N q t + w786239 N q := by unfold w786239; omega
  have hN : N ≤ N ^ 2 * (w852908 N q t + w786239 N q) :=
    calc N ≤ N * N := Nat.le_mul_self N
      _ = N ^ 2 * 1 := by ring
      _ ≤ N ^ 2 * (w852908 N q t + w786239 N q) := Nat.mul_le_mul_left _ hs
  have h2 := Nat.mul_le_mul_left d hN
  unfold w391680 w493496
  nlinarith [Nat.zero_le ((4 * w907265 N q t + 4) * (w907265 N q t + 1) * (w818331 N t + 1))]

theorem w100913 : w391680 N q d t * (w851471 N q d t + 1) + w376178 N q d t + 1 ≤ w973357 N q d t := by
  unfold w973357
  set S := w391680 N q d t * (w851471 N q d t + 1) + w376178 N q d t + w710829 N q t + w823957 N q t + 4
  calc w391680 N q d t * (w851471 N q d t + 1) + w376178 N q d t + 1 ≤ S := by omega
    _ ≤ S ^ 4 := Nat.le_self_pow (by norm_num) S

theorem w530594 : (w907265 N q t + 1) * w376178 N q d t ≤ w898457 N q d t u := by
  have key : ∀ S : ℕ, w907265 N q t + 1 ≤ S → w376178 N q d t ≤ S → (w907265 N q t +
      1) * w376178 N q d t ≤ S ^ 8 :=
    fun S h1 h2 => calc (w907265 N q t + 1) * w376178 N q d t ≤ S * S := Nat.mul_le_mul h1 h2
      _ = S ^ 2 := (sq S).symm
      _ ≤ S ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold w898457
  exact key _ (by omega) (by omega)

theorem w095145 : 1 ≤ w898457 N q d t u := by
  unfold w898457
  exact Nat.one_le_pow _ _ (by omega)

theorem w296719 {d : ℕ} (hd : 1 ≤ d) (h' : ℝ) :
    w311434 N q d t u h' 0 / d = (2 * w493496 N q d t * w851471 N q d t + w493496 N q d t + 1) * w391680 N q d t := by
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp only [w311434]
  field_simp
end w849280

section w634043
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem w412885 {M M' M'' : Submodule K (v129527 K dep)} (h : M' ≤
    M'') : M * M' ≤ M * M'' :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul hm (h hn)

theorem w205499 {M : Submodule K (v129527 K dep)} {x y : ℝ} {F G : v129527 K dep} (hF : F ∈ M *
    w271546 p dep K 1 x)
    (hG : G ∈ w271546 p dep K 1 y) : G * F ∈ M * w271546 p dep K 1 (x + y) := by
  refine Submodule.mul_induction_on hF (fun m hm r hr => ?_) (fun a b ha hb => ?_)
  · rw [show G * (m * r) = m * (r * G) by ring]
    exact Submodule.mul_mem_mul hm (w294710 hr hG)
  · rw [mul_add]; exact add_mem ha hb

theorem w200781 {M : Submodule K (v129527 K dep)} {x y : ℝ} (hxy : x ≤ y) {F : v129527 K dep}
    (hF : F ∈ M * w271546 p dep K 1 x) : F ∈ M * w271546 p dep K 1 y :=
  w412885 (fun _ h => w688939 hxy h) hF

theorem w923914 {M : Submodule K (v129527 K dep)} {x y F : v129527 K dep} {c c' : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ w271546 p dep K 1 c) (hy : y ∈ w271546 p dep K 1 c) (hF : F ∈ w271546 p dep K 1 c') (h : x - y ∈
        M) (T : ℕ) :
    (x ^ T - y ^ T) * F ∈ M * w271546 p dep K 1 ((T - 1 : ℝ) * c + c') := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  rw [← geom_sum₂_mul, mul_comm _ (x - y), mul_assoc]
  refine Submodule.mul_mem_mul h (w294710 (Submodule.sum_mem _ fun a ha => ?_) hF)
  have ha := Finset.mem_range.1 ha
  refine w688939 ?_ (w294710 (w539713 hx a) (w539713 hy (T - 1 - a)))
  have : ((a : ℕ) : ℝ) + ((T - 1 - a : ℕ) : ℝ) = (T - 1 : ℝ) := by
    rw [← Nat.cast_add, show a + (T - 1 - a) = T - 1 by omega, Nat.cast_sub (by omega),
        Nat.cast_one]
  nlinarith
end w634043

section objects
variable (p) (N q d t : ℕ)

abbrev w211469 : Type := v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1

abbrev w951530 : Type := v129527 (w080701.w702044 p) fun _ : w813276 N q d (w818331 N
    t) × Fin d => w907265 N q t + 1

def w593775 (l : w549288 N q d (w818331 N t) × Fin d) : v973332 fun _ : w549288 N q d (w818331 N
    t) × Fin d => w907265 N q t + 1 :=
  ⟨(l, 0), Nat.succ_pos _⟩

def w650828 (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) :
    w300491 p (Fin (N + 1)) (w211469 p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (w211469 p N q d t))
    (w317477 p _ (w080701.w702044 p) (w549288.f670928 ρ, i)) fun k =>
      ∑ b, WittVector.map (C : w080701.w702044 p →+* w211469 p N q d t) (a b) *
        w317477 p _ (w080701.w702044 p) (w549288.n ρ k b, i)

def w507187 (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) :
    w300491 p (Fin (N + 1)) (w951530 p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (w951530 p N q d t)) 0 fun k =>
    ∑ b, WittVector.map (C : w080701.w702044 p →+* w951530 p N q d t) (-a b) *
      w317477 p _ (w080701.w702044 p) ((.inl (ρ, k, b) : w813276 N q d (w818331 N t)), i)

variable {R : Type} [CommRing R]

def w912127 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R)
    (i : Fin d) (f : Fin q) (P : v129527 (w080701.w702044 p) fun _ : Fin N => w907265 N q t + 1) :
    v129527 (w080701.w702044 p) fun _ : Fin (N + 1) => w907265 N q t + 1 :=
  ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1) (w357467 p (w080701.w702044 p) (w907265 N q t) N)
    (ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1)
      (w258180 p (w080701.w702044 p) (w907265 N q t) N (w784456 p N q d σ B i f)) P)

def w650449 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix (Fin N)
    (Fin N) R)
    (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) : w300491 p (Fin (N + 1)) (w211469 p N q d t) :=
  w300491.map (ev (w080701.w702044 p) (fun _ : w813276 N q d (w818331 N t) × Fin d => w907265 N q t + 1)
    (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1))).toRingHom (w507187 p N q d t i ρ
        a)

def w954045 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R)
    (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (P : v129527 (w080701.w702044 p) fun _ : Fin N => w907265
        N q t + 1) :
    w211469 p N q d t :=
  ∑ I ∈ (w073250 p _ (w080701.w702044 p) (w912127 p N q d t σ B i (w546357 ρ) P)).support with v957260 p 1 I < 1,
    ev (w080701.w702044 p) _ (w650828 p N q d t i ρ a) (D p (w080701.w702044 p) I (w912127 p N q d t
        σ B i (w546357 ρ) P)) *
      ev (w080701.w702044 p) _ (w650449 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i ρ a) (monomial I 1)
end objects

section chain

theorem w261946 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ) (y :
    WittVector p S) :
    WittVector.map f (w229949 p n y) = w229949 p n (WittVector.map f y) := by
  simp only [w229949, map_sum, map_mul, map_pow, map_neg, map_sub, WittVector.map_teichmuller,
    WittVector.map_coeff]

theorem w544662 {S : Type} [CommRing S] {n k : ℕ} (hn : 0 < n) {y y' : WittVector
    p S}
    (h : WittVector.truncate n y = WittVector.truncate n y') :
    WittVector.truncate n (w229949 p k y) = WittVector.truncate n (w229949 p k y') := by
  have hc : y.coeff 0 = y'.coeff 0 := (w711854.w763967.1 h) 0 hn
  simp only [w229949, map_sum, map_mul, map_pow, map_neg, map_sub, h, hc]

theorem w290994 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p S) :
    WittVector.truncate n (w229949 p n y * y) = WittVector.truncate n (WittVector.teichmuller p
        (y.coeff 0 ^ n)) := by
  refine w711854.w763967.2 fun j hj => ?_
  rw [mul_comm (w229949 p n y) y, map_pow]
  exact w721877 p S n y j hj

theorem w332409 {K ι S : Type} [Field K] [CommRing S] [Algebra K S] (n : ℕ) (z :
    w300491 p ι S)
    (l : ι) : WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : v129527 K (fun _ : ι =>
        n) →+* S)
      (w317477 p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) :=
  w920867 (dep := fun _ : ι => n) (K := K) z l

theorem w329631 {K ι S : Type} [Field K] [CommRing S] [Algebra K S] {dep : ι →
    ℕ} (z : w300491 p ι S)
    (c : WittVector p K) : WittVector.map (ev K dep z : v129527 K dep →+* S) (WittVector.map (C : K →+*
        v129527 K dep) c) =
      WittVector.map (algebraMap K S) c := by
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact (ev K dep z).commutes (c.coeff j)

omit [Fact p.Prime] in
theorem w945139 {K ι : Type} [Field K] (m : ℕ) (l : ι) :
    (w317477 p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : v973332 fun _ : ι => m +
        1) := by
  simp only [w317477, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  try rfl

theorem w048912 {R : Type} [CommRing R] (N q d t : ℕ) (σ : Fin d → (R →+* WittVector p
    (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin
        N) (i ρ : Fin d)
    (k : Fin N) (b : Fin (N - 1)) :
    w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1) ((.inl (ρ, k, b) : w813276 N q d (w818331 N
        t)), i) =
      w317477 p _ (w080701.w702044 p) (w549288.n ρ k b, i) - w317477 p _ (w080701.w702044 p) (w549288.f670928 ρ, i) *
        ∑ j, WittVector.map (C : w080701.w702044 p →+* w211469 p N q d t) (σ i (B (w546357 ρ) k j)) *
          w317477 p _ (w080701.w702044 p) (w549288.y b j, i) := by
  simp only [w825996, w313563, w693312, w754774, eval₂_sub, eval₂_mul, eval₂_X, eval₂_sum, eval₂_C,
      RingHom.comp_apply]

end chain

section w781483
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem w687291 (hF : w172714) (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin
        N) (i ρ : Fin d)
    (w557112 : (σ i (B (w546357 ρ)).det).coeff 0 ≠ 0) (a : Fin (N - 1) → WittVector p (w080701.w702044 p))
    (P : v129527 (w080701.w702044 p) fun _ : Fin N => w907265 N q t + 1) (W : ℕ)
    (hW : ∀ (S : Type) [CommRing S] [Algebra (w080701.w702044 p) S] (z : w300491 p (Fin N) S) (x : S),
      ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1) (fun j => WittVector.teichmuller p x *
          z j) P =
        x ^ W * ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1) z P) :
    X (w593775 N q d t (w549288.f670928 ρ, i)) ^ ((w907265 N q t + 1) * W) *
        ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1) (w678172 p N q d t (w907265 N q t + 1) i
            a) P =
      ev (w080701.w702044 p) (fun _ : Fin (N + 1) => w907265 N q t + 1)
        (w650828 p N q d t i ρ a + w650449 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i ρ a)
        (w912127 p N q d t σ B i (w546357 ρ) P) := by
  classical
  set z := w650828 p N q d t i ρ a + w650449 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i ρ a with hz
  set ε : WittVector p (w211469 p N q d t) := w317477 p _ (w080701.w702044 p) (w549288.f670928 ρ, i) with hε
  set x := w678172 p N q d t (w907265 N q t + 1) i a with hx
  set w139207 : Matrix (Fin N) (Fin N) (WittVector p (w080701.w702044 p)) := (B (w546357 ρ)).map (σ i) with w536209
  have hdet' : w139207.det.coeff 0 ≠ 0 := by
    rw [w536209, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact w557112
  set w : w300491 p (Fin N) (w211469 p N q d t) := fun j => w229949 p (w907265 N q t + 1) ε * ε * x j with hw
  have hε0 : ε.coeff 0 = X (w593775 N q d t (w549288.f670928 ρ, i)) := w945139 (w907265 N q t) _
  have h1 : ev (w080701.w702044 p) (fun _ : Fin N => (w907265 N q t + 1)) w P = X (w593775 N q d t (w549288.f670928
      ρ, i)) ^ ((w907265 N q t + 1) * W) * ev (w080701.w702044 p) _ x P := by
    have e1 : ev (w080701.w702044 p) (fun _ : Fin N => (w907265 N q t + 1)) w =
        ev (w080701.w702044 p) _ (fun j => WittVector.teichmuller p (X (w593775 N q d t (w549288.f670928 ρ, i))
            ^ (w907265 N q t + 1)) * x j) := by
      refine w480998 fun j => ?_
      show WittVector.truncate (w907265 N q t + 1) (w229949 p (w907265 N q t + 1) ε * ε * x
          j) = WittVector.truncate (w907265 N q t + 1) (WittVector.teichmuller p _ * x j)
      rw [map_mul, w290994, hε0, ← map_mul]
    rw [e1, pow_mul]
    exact hW _ _ _
  have h2 := hF p (w080701.w702044 p) (w907265 N q t) N w139207 hdet' (w211469 p N q d t) w P
  have w333658 : z 0 = ε := by
    simp [hz, w650828, w650449, w507187, w300491.map, hε]
  have w579332 : ∀ k : Fin N, WittVector.truncate (w907265 N q t + 1) (z
      k.succ) = WittVector.truncate (w907265 N q t + 1)
      (∑ b, WittVector.map (C : (w080701.w702044 p) →+* w211469 p N q d t) (a b) * (ε *
        ∑ j, WittVector.map (C : (w080701.w702044 p) →+* w211469 p N q d t) (σ i (B (w546357 ρ) k j)) *
          w317477 p _ (w080701.w702044 p) (w549288.y b j, i))) := by
    intro k
    have e2 : ∑ b, WittVector.map (C : (w080701.w702044 p) →+* w211469 p N q d t) (a b) * (ε *
        ∑ j, WittVector.map (C : (w080701.w702044 p) →+* w211469 p N q d t) (σ i (B (w546357 ρ) k
            j)) * w317477 p _ (w080701.w702044 p) (w549288.y b j, i)) =
        ∑ b, WittVector.map (C : (w080701.w702044 p) →+* w211469 p N q d t) (a
            b) * w317477 p _ (w080701.w702044 p) (w549288.n ρ k b, i) +
        ∑ b, WittVector.map (algebraMap (w080701.w702044 p) (w211469 p N q d t)) (-a b) *
          w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1) ((.inl (ρ, k, b) : w813276 N q d
              (w818331 N t)), i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [w048912, map_neg, MvPolynomial.algebraMap_eq]
      ring
    rw [e2]
    simp only [hz, Pi.add_apply, w650828, w650449, w507187, w300491.map, Fin.cases_succ,
        map_add, map_sum,
      map_mul, AlgHom.toRingHom_eq_coe, w329631, w332409]
  have h3 : ev (w080701.w702044 p) (fun _ : Fin N => (w907265 N q t + 1)) (w300491.map (ev (w080701.w702044 p)
      (fun _ : Fin (N + 1) => (w907265 N q t + 1)) z : (v129527 (w080701.w702044 p) fun _ : Fin (N + 1) => w907265
          N q t + 1) →+* w211469 p N q d t)
      (w357467 p (w080701.w702044 p) (w907265 N q t) N)) =
      ev (w080701.w702044 p) _ (fun k => ∑ j, WittVector.map (algebraMap (w080701.w702044 p) (w211469 p N
          q d t)) (w139207 k j) * w j) := by
    refine w480998 fun k => ?_
    show WittVector.truncate (w907265 N q t + 1) (WittVector.map (ev (w080701.w702044 p) (fun _ : Fin (N
        + 1) => (w907265 N q t + 1)) z : (v129527 (w080701.w702044 p) fun _ : Fin (N + 1) => w907265 N q t +
            1) →+* w211469 p N q d t)
      (w229949 p (w907265 N q t + 1) (w317477 p _ (w080701.w702044 p) 0) * w317477 p _ (w080701.w702044 p)
          k.succ)) = _
    rw [map_mul, w261946, map_mul, w544662 (Nat.succ_pos _)
        (w332409 (w907265 N q t + 1) z 0),
      w332409 (w907265 N q t + 1) z k.succ, w333658, w579332 k, ← map_mul]
    refine congrArg (WittVector.truncate (w907265 N q t + 1)) ?_
    simp only [hw, hx, w678172, w536209, Matrix.map_apply, MvPolynomial.algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [w912127, w968919, h3, show w784456 p N q d σ B i (w546357 ρ) = w139207⁻¹ from rfl, h2, h1]
end w781483

end w403962.w560503
