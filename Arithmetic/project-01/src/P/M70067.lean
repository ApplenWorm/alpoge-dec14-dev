import P.M46917
import P.M96989
import P.M56420
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w456828.C
open MvPolynomial Module Matrix w901613.w546555
open E291425 (w687479 w704041 w042895)
open w955610 (v818239)
noncomputable section

abbrev w463224 (N : ℕ) : Type := E291425.v838904 w687479 N
abbrev v288669 (N : ℕ) : Type := w704041 w687479 N
abbrev w480226 (N : ℕ) : Type := Fin (N + 1) → w687479
def v930451 (f : w463224 2) (y : w480226 2) : Prop := ∃ (m n : ℕ) (c : w687479), m < n ∧ f.v987712^[n] y = c • f.v987712^[m] y
def w559729 (f : w463224 2) (g : GL (Fin 3) w687479) (U : ℝ) : Prop := ∀ y, v930451 f y → v818239 (g.1 *ᵥ y) ≤ U
def v926915 (A : v288669 2) : ℝ := v818239 fun α : A.support => A.coeff α
def w943200 (f : w463224 2) (H : ℝ) : Prop := 2 ≤ f.d ∧ 1 ≤ H ∧ w559729 f 1 H ∧ ∀ i α, v818239 ![1, (f.F i).coeff α] ≤ H
def w036667 (k : ℕ) (A : v288669 2) : Prop := w042895 A ∧ A.totalDegree ≤ k
def w954675 (e : ℕ) (A : Fin 2 → v288669 2) : Prop := ∀ i, (A i).IsHomogeneous e
def w369169 (f : w463224 2) (e : ℕ) (A : Fin 2 → v288669 2) (ψ : w463224 1) : Prop := w954675 e A ∧ ψ.d = f.d ∧ ∀ i, f.pull (A i) = bind₁ A (ψ.F i)
def w153461 {κ : Type} [Field κ] (A B : Fin 2 → w704041 κ 2) : Prop := ¬ AlgebraicIndependent κ ![v099498 (A 0) (A 1), v099498 (B 0) (B 1)]
def v593690 (k : ℕ) (ι : Fin 3 → v288669 1) (A : Fin 2 → v288669 2) : Prop := ∃ (k' : ℕ) (a : Fin 2 → v288669 1), k' ≤ k ∧ a ≠ 0 ∧
  (∀ i, (a i).IsHomogeneous k') ∧ ∑ i, a i * bind₁ ι (A i) = 0
def w381933 (ι : Fin 3 → v288669 1) (A : v288669 2) : Set w047994 := {a | eval (v749107 ι a.rep) A = 0}
def w498032 (ι : Fin 3 → v288669 1) (t : w480226 1) : Prop := ¬ LinearIndependent w687479 fun (s : Fin 2) (i : Fin 3) => eval t (pderiv s (ι i))
def w750724 (f : w463224 2) (E : v288669 2) (L : ℕ) : Prop := Prime E ∧ w042895 E ∧
  ∀ s t, s < t → t ≤ L → ∀ V, Prime V → E ∣ (f.pow s).pull V → ¬ E ∣ (f.pow t).pull V
def v817492 (β : ℕ) (E : Fin 4 → v288669 2) : Prop := (∀ i, Prime (E i) ∧ w036667 β (E i)) ∧ ∀ i j, E i ∣ E j → i = j
def w619618 (f : w463224 2) (J β : ℕ) (H : ℝ) : Prop := ∃ E V : Fin 4 → v288669 2, v817492 β E ∧
  ∀ i, w036667 β (V i) ∧ v926915 (V i) ≤ H ∧ E i ∣ (f.pow J).pull (V i)
def w732326 {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] (f : E291425.v838904 κ 2) (b n : ℕ) (q : w704041 Ω 2) : Prop :=
  w042895 q ∧ ∀ i ≤ n, ∃ r, w042895 r ∧ r.totalDegree ≤ b ∧ q ∣ w901613.w546555.up Ω (f.pow i) r
structure w681938 (E : Fin 4 → v288669 2) (e r : ℕ) (M : Fin (r + 3) → v288669 2) : Prop where
  mon : ∀ k, ∃ (c : w687479) (a : Fin 4 → ℕ), c ≠ 0 ∧ M k = C c * ∏ i, E i ^ a i
  hom : ∀ k, (M k).IsHomogeneous e
  sum : ∑ k, M k = 0
  ind : LinearIndependent w687479 fun k : Fin (r + 2) => M k.succ
def v224196 {r : ℕ} (M : Fin (r + 3) → v288669 2) : Fin 2 → v288669 2 := ![M 1, M 2]
def w596062 (A : Fin 2 → v288669 2) (G : v288669 2) : v288669 2 := (of fun i j : Fin 3 => pderiv j (![A 0, A 1, G] i)).det
def w338389 (A H : Fin 2 → v288669 2) : Fin 2 → v288669 2 := ![w596062 A (H 0) * H 1, w596062 A (H 1) * H 0]
def w562726 (A : Fin 2 → v288669 2) (E : v288669 2) : Prop := ∃ c : Fin 2 → w687479, c ≠ 0 ∧ E ∣ ∑ i, c i • A i
def w181940 (A H : Fin 2 → v288669 2) : Prop := (∀ i, Prime (H i) ∧ w042895 (H i) ∧ ¬ H i ∣ w596062 A (H i)) ∧ ¬ H 0 ∣ H 1

def ex (δ : ℕ) : ℕ := T (220 * δ) δ
structure w063846 (δ n : ℕ) : Type 1 where
  K : Type
  [w397363 : Field K]
  [w086941 : NumberField K]
  f : w901613.w201436 K δ
  σ : K →+* w687479
  (D J : ℕ)
  C : w901613.w572913 f σ n D (n * (finrank ℚ K * D) ^ ex δ) (3 * J)
  g : GL (Fin 3) w687479
  (U τ : ℝ)
  w641148 : n * D ^ ex δ ≤ δ ^ J
  one : 1 ≤ τ ∧ 1 ≤ U
  flat : w901613.Flat f σ g U
  low : ∀ j ≤ 3 * J, w901613.w135607 τ (C.X j)
  w757149 : ¬ ∃ g', w901613.Flat f σ g' (n * (D : ℝ) ^ ex δ * (τ + U / (δ : ℝ) ^ J))
attribute [instance] w063846.w397363 w063846.w086941
structure w151962 (f : w463224 2) (R : ℕ) where
  m : ℕ → ℕ
  ι : ℕ → Fin 3 → v288669 1
  q : ℕ → v288669 2
  φ : ℕ → w463224 1
  pr : ∀ j, w682678 (m j) (ι j) (q j)
  step : ∀ j < R, (φ j).d * m (j + 1) = f.d * m j ∧ (φ j).d ≤ f.d ^ 2 ∧
    ∃ c : w687479, c ≠ 0 ∧ ∀ i, (φ j).pull (ι (j + 1) i) = C c * bind₁ (ι j) (f.F i)
  ne : ∀ i ≤ R, ∀ j ≤ R, q i ∣ q j → i = j
structure w201609 (f : w463224 2) (n J : ℕ) extends w151962 f (3 * J) where
  D : ℕ
  (U θ : ℝ)
  X : ℕ → Set (w480226 1)
  w942729 : w943200 f U
  le : ∀ j ≤ 3 * J, m j ≤ D
  w641148 : n * D ^ ex f.d ≤ f.d ^ J
  pos : 1 ≤ θ
  gen : ∀ j ≤ 3 * J, w901613.v893965 (n * D) (X j)
  maps : ∀ j < 3 * J, ∀ t ∈ X j, ∃ c : w687479, c ≠ 0 ∧ c • (φ j).v987712 t ∈ X (j + 1)
  low : ∀ j ≤ 3 * J, ∀ t ∈ X j, v818239 t ≤ θ
  t1 : ∀ j ≤ 2 * J, ∀ (k : ℕ) V, w036667 k V → v926915 V ≤ k * U → ¬ q (j + J) ∣ V → ∀ t,
    eval (v749107 (ι j) t) ((f.pow J).pull V) = 0 → v818239 t ≤ (k + 2) ^ 3 * θ
  t2 : ∀ i ≤ 2 * J, ∀ j ≤ 2 * J, i ≠ j → ∀ t, eval (v749107 (ι j) t) (q i) = 0 → v818239 t ≤ θ
  w823203 : ∀ j ≤ 2 * J, ∀ k ≤ J, ∀ t, w498032 (fun i => bind₁ (ι j) ((f.pow k).F i)) t → v818239 t ≤ θ
  one : ∀ j ≤ 3 * J, ∀ (l k : ℕ) (G : v288669 2) (Z : Set (w480226 2)), 0 < l → w036667 k G → k * f.d ^ l ≤ n → (∀ y ∈ Z, eval y G = 0) →
    (∀ y ∈ Z, ∀ c : w687479, c • y ∈ Z) → (∀ y, y ∈ Z ↔ (f.pow l).v987712 y ∈ Z) → {a : w047994 | v749107 (ι j) a.rep ∈ Z}.Subsingleton
  fx : ∀ l e A ψ, 0 < l → T 40 (f.d + l + e) ≤ n → w369169 (f.pow l) e A ψ → ∀ j ≤ 3 * J, v593690 0 (ι j) A
  w757149 : ∀ g, ¬ w559729 f g (n * D * θ)
def w201609.w568236 {f n J} (c : w201609 f n J) (k : ℕ) (A : Fin 2 → v288669 2) (j : ℕ) : Prop :=
  w901613.w932892 k (c.X j) fun t => v818239 (fun i => eval (v749107 (c.ι j) t) (A i)) ≤ k * c.D * c.θ

def w693383 : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ n D m l e : ℕ) (f : w901613.w201436 K δ) (σ : K →+* w687479) (C : w901613.w478944 σ m)
  (X : Set (w901613.v954643 K 1)) (F : w463224 2) A ψ, 2 ≤ δ → F.d = δ → (∀ i, F.F i = map σ (f.F i)) → m ≤ D →
  w901613.v893965 (n * (finrank ℚ K * D) ^ 1100) X → (∀ t ∈ X, f.v930451 fun i => eval t (C.ι i)) → 0 < l → T 40 (δ + l + e) ≤ n →
  w369169 (F.pow l) e A ψ → v593690 0 (fun i => map σ (C.ι i)) A
def w459012 : Prop := ∀ δ n, 2 ≤ δ → T 30 δ ≤ n → ∀ d : w063846 δ (n * n), ∃ f : w463224 2, f.d = δ ∧ Nonempty (w201609 f n d.J)
def w720146 : Prop := ∀ f R (c : w151962 f R) j k, j + k ≤ R → (comp (fun i => c.φ (j + i)) k).d * c.m (j + k) = f.d ^ k * c.m j ∧
  ∃ a : w687479, a ≠ 0 ∧ ∀ i, (comp (fun i => c.φ (j + i)) k).pull (c.ι (j + k) i) = C a * bind₁ (c.ι j) ((f.pow k).F i)
def w018890 : Prop := ∀ (F : w463224 2) (Φ : w463224 1) m ι q (ι' : Fin 3 → v288669 1) (a : w687479), w682678 m ι q → a ≠ 0 →
  (∀ i, Φ.pull (ι' i) = C a * bind₁ ι (F.F i)) → (w381933 ι F.v511422).Subsingleton → Φ.d < 2 * m
def w355143 : Prop := ∀ (κ : Type) [Field κ] (e : ℕ) (A B : Fin 3 → w704041 κ 2) (d : Fin 3 → ℕ), (∀ i, d i ≤ e ∧ B i ≠ 0 ∧
  (A i).IsHomogeneous (d i) ∧ (B i).IsHomogeneous (d i)) → ∃ R : MvPolynomial (Fin 3) κ, R ≠ 0 ∧ R.totalDegree ≤ T 2 e ∧
    aeval (fun i => v099498 (A i) (B i)) R = 0
def w226838 : Prop := ∀ e d d' A B, d ≤ e → d' ≤ e → w954675 d A → w954675 d' B → ¬ w153461 A B → ∃ G, w036667 (T 4 e) G ∧
  ∀ m ι q k, w682678 m ι q → ¬ q ∣ G → v593690 k ι A → v593690 k ι B → m ≤ T 4 e * k
def w573577 : Prop := ∀ (f : w463224 2) e P, 2 ≤ f.d → w954675 e P → LinearIndependent w687479 P → w153461 P (fun i => f.pull (P i)) →
  (∃ e' ≤ e, ∃ A ψ, w369169 f e' A ψ ∧ ∃ (ρ : w463224 1) (h : v288669 2), ∀ i, P i = h * bind₁ A (ρ.F i)) ∧
    (Prime (P 0) → ∃ ψ, w369169 f e P ψ)
def w188430 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (k₀ : Subfield k) (f : E291425.v838904 k 2) (e : ℕ)
  (P : Fin 2 → w704041 k 2) (Y : Set (Fin 3 → k)), w901613.w885523.w366016 k₀ → 2 ≤ f.d → (∀ i, (P i).IsHomogeneous e) →
  ¬ w153461 P (fun i => f.pull (P i)) → w901613.v893965 (T 4 (e + f.d)) Y →
  (∀ y ∈ Y, ∀ i ≤ 2, ∃ a ∈ k₀, eval (f.v987712^[i] y) (P 0) = a * eval (f.v987712^[i] y) (P 1)) → w901613.w885523.w219229 k₀ f.d f.F
def w756968 : Prop := ∀ (f : w463224 2) (H : ℝ), 2 ≤ f.d → 1 ≤ H → (∀ i α, v818239 ![1, (f.F i).coeff α] ≤ H) → w559729 f 1 ((T 10 f.d : ℕ) * H)
def w945355 : Prop := ∀ (f : w463224 2) e P (Y : Set (w480226 2)) (H : ℝ), 2 ≤ f.d → 1 ≤ H → w954675 e P → ¬ w153461 P (fun i => f.pull (P i)) →
  w901613.v893965 (T 6 (e + f.d)) Y → (∀ y ∈ Y, ∀ i ≤ 2, v818239 (fun s => eval (f.v987712^[i] y) (P s)) ≤ H) →
    ∃ g, w559729 f g ((T 50 (e + f.d) : ℕ) * H)
def w433369 : Prop := ∀ f n J (c : w201609 f n J) l e P, 0 < l → T 40 (f.d + l + e) ≤ n → w954675 e P → LinearIndependent w687479 P →
  w153461 P (fun i => (f.pow l).pull (P i)) → ∀ j ≤ 3 * J, v593690 0 (c.ι j) P
def w989175 : Prop := ∀ f n J (c : w201609 f n J) l e k P (S : Finset ℕ), 0 < l → T 60 (f.d + l + e + k) ≤ n → w954675 e P →
  LinearIndependent w687479 P → T 10 (f.d + l + e) < ∑ j ∈ S, c.m j → (∀ j ∈ S, j + 2 * l ≤ 3 * J ∧ ∀ i ≤ 2, c.w568236 k P (j + i * l)) →
    ∀ j ≤ 3 * J, v593690 0 (c.ι j) P
def w088517 : Prop := ∀ β E, v817492 β E → ∃ e r M, e + r ≤ T 4 β ∧ w681938 E e r M
def w490898 : Prop := ∀ (τ : Type) [Fintype τ] (N : ℕ) (G : τ → v288669 1) (H : ℝ), 0 ≤ H → (∀ k, G k ≠ 0 ∧ (G k).IsHomogeneous N ∧
  ∀ t, eval t (G k) = 0 → v818239 t ≤ H) → ∃ a : τ → w687479, (∀ k, a k ≠ 0 ∧ ∀ α, v818239 ![1, a k * (G k).coeff α] ≤ N * (H + 1)) ∧
    ∀ t, v818239 (fun k => a k * eval t (G k)) ≤ Fintype.card τ * N * (H + v818239 t + 1)
def w802459 : Prop := ∀ E e r M (Y : Set (w480226 2)) (a : Fin (r + 3) → w687479) (H : ℝ), w681938 E e r M → w901613.v893965 e Y → 1 ≤ H → (∀ k, a k ≠ 0) →
  (∀ y ∈ Y, v818239 (fun k => a k * eval y (M k)) ≤ H) → ∀ y ∈ Y, v818239 (fun s => eval y (v224196 M s)) ≤ (r + 5) ^ 3 * H
def w091329 : Prop := ∀ b m ι q, w682678 m ι q → w731930 (T 20 b) 1 ≤ m → ∀ A, w036667 b A →
  (∀ B, w036667 b B → IsRelPrime A B → (w381933 ι A ∩ w381933 ι B).encard ≤ (8 * m : ℕ)) ∧
    (Squarefree A → {a : w047994 | w629898 (bind₁ ι A) a.rep}.encard ≤ (8 * m : ℕ))
def w151962.w102026 {f R} (c : w151962 f R) (L j₀ : ℕ) : Prop :=
  L ≤ j₀ ∧ j₀ + L ≤ R ∧ w731930 (T 25 L) 1 ≤ c.m j₀ ∧ ∀ i ≤ L, c.m (j₀ + i) ≤ f.d * c.m j₀
structure w990750 {f R} (c : w151962 f R) (j₀ w b u : ℕ) (N : ℕ → ℕ → Set w047994 → Prop) (φ : ℕ → w047994 → w047994) : Prop where
  app : ∀ j < j₀ + w, ∀ a, ∃ x : w687479, v749107 (c.ι (j + 1)) (φ j a).rep = x • f.v987712 (v749107 (c.ι j) a.rep)
  mono : ∀ k k' j s s', k ≤ k' → s ⊆ s' → N k j s' → N k' j s
  union : ∀ k k' j s s', N k j s → N k' j s' → N (k + k') j (s ∪ s')
  pre : ∀ k, ∀ j < j₀ + w, ∀ s, N k (j + 1) s → N (f.d * k) j (φ j ⁻¹' s)
  w373349 : ∀ k, ∀ j < j₀ + w, ∀ s, N k j s → N (f.d * k) (j + 1) (φ j '' s)
  card : ∀ j < j₀ + w, j₀ ≤ j → N 1 (j + 1) {a | (φ j ⁻¹' {a}).ncard ≠ (c.φ j).d}
  inj : ∀ j < j₀ + w, ∀ a a', φ j a = φ j a' → (∃ x : w687479, v749107 (c.ι j) a'.rep = x • v749107 (c.ι j) a.rep) → a ∉ w381933 (c.ι j) f.v511422 → a = a'
  pull : ∀ j < j₀ + w, j₀ ≤ j → ∃ s, N 1 j s ∧ ∀ A, w042895 A → ∀ a ∉ s,
    (w629898 (bind₁ (c.ι j) (f.pull A)) a.rep ↔ w629898 (bind₁ (c.ι (j + 1)) A) (φ j a).rep)
  w073250 : ∀ j ≤ j₀ + w, j₀ ≤ j → ∀ A B, w036667 b A → w036667 b B → IsRelPrime A B → N 1 j (w381933 (c.ι j) A ∩ w381933 (c.ι j) B)
  sq : ∀ j ≤ j₀ + w, j₀ ≤ j → ∀ A, w036667 b A → Squarefree ((f.pow u).pull A) → N 1 j {a | w629898 (bind₁ (c.ι j) A) a.rep}
def w435170 : Prop := ∀ f R (c : w151962 f R) L j₀ w b ω, 2 ≤ f.d → c.w102026 L j₀ → f.d + w + b + ω + 5 ≤ L →
  ∃ φ, w990750 c j₀ w b (ω + 5) (fun k j s => ω * s.encard ≤ (k * c.m j : ℕ)) φ
def w442963 : Prop := ∀ f R (c : w151962 f R) ω L j₀ j E, 2 ≤ f.d → T (200 * f.d) (f.d + ω) ≤ L → c.w102026 L j₀ → j₀ ≤ j → j ≤ j₀ + 4 →
  w750724 f E L → E ∣ f.v511422 → (c.m j : ℕ∞) < ω * (w381933 (c.ι j) E).encard → ∃ B, T 40 (B + f.d) ≤ L ∧ w732326 f B (T 40 (B + f.d)) E
def w945029 : Prop := ∀ f R (c : w151962 f R) j E, 2 ≤ f.d → j + 4 ≤ R → w750724 f E 4 → E ∣ f.v511422 → T 30 f.d ≤ c.m j →
  (∀ i ≤ 4, (T 20 f.d : ℕ) * (w381933 (c.ι (j + i)) E).encard ≤ c.m (j + i)) →
    ∃ e ≤ T 10 f.d, ∃ P, w954675 e P ∧ LinearIndependent w687479 P ∧ w153461 P fun i => f.pull (P i)
def w296086 : Prop := v011509 fun κ Ω _ _ _ f => ∀ b (q : w704041 Ω 2), Prime q → w732326 f b (T 10 (b + f.d)) q →
  (∃ a ∈ v325187 q, Transcendental κ a) → v251885 f b q
def w316062 : Prop := ∀ f (H : ℝ) B E J, w943200 f H → w750724 f E (T 40 (B + f.d)) → w732326 f B (T 40 (B + f.d)) E →
  w619618 f J B ((T 50 (B + f.d) : ℕ) * H)
def w795233 : Prop := ∀ f (H : ℝ) L J, w943200 f H → 4 ≤ J → (∀ E, E ∣ f.v511422 → ¬ w750724 f E L) →
  w619618 f J (T 5 (L + f.d)) ((T 32 (L + f.d) : ℕ) * H) ∨ ∃ G, w036667 (T 3 f.d) G ∧ f.v511422 ∣ G ∧ ∀ y, eval y G = 0 ↔ eval (f.v987712 y) G = 0
def w526792 : Prop := ∀ f n J (c : w201609 f n J) β j, f.d ≤ β → T 80 β ≤ n → j + 15 * β ≤ 2 * J → w619618 f J β (β * c.U) →
  T 20 β ≤ c.m j → False
def w684183 : Prop := ∀ f n J (c : w201609 f n J) j₀, T (300 * f.d) f.d ≤ n → j₀ ≤ J → ¬ c.w102026 (T (220 * f.d) f.d) j₀
def w151962.v393366 {f R} (c : w151962 f R) (G : v288669 2) (i j : ℕ) : Prop := i ≠ j ∧ ∃ y, eval y (c.q i) = 0 ∧ eval y (c.q j) = 0 ∧ eval y G ≠ 0
def w564580 : Prop := ∀ m (ι : Fin 3 → v288669 1) q (y : w480226 2), w682678 m ι q → eval y q = 0 → ∃ t, v749107 ι t = y
def w716099 : Prop := ∀ f n J (c : w201609 f n J) (a : Fin 4 → ℕ) e r M j (S : Finset ℕ), w681938 (c.q ∘ a) e r M → e ≤ n → (∀ i, a i ≤ 2 * J) →
  j ≤ 2 * J → e < S.card → (∀ i ∈ S, i ≤ 2 * J ∧ c.v393366 (∏ k, c.q (a k)) i j) →
    c.w568236 (T 5 (e + r)) (v224196 M) j ∧ ¬ ∀ i ≤ 3 * J, v593690 0 (c.ι i) (v224196 M)
def w102268 : Prop := ∀ f R (c : w151962 f R) Q j₀ w G (S : Finset ℕ), f.d ≤ Q → T 40 Q ≤ w → j₀ + w ≤ R → w036667 Q G → w ≤ Q * S.card →
  (∀ j ∈ S, j₀ ≤ j ∧ j < j₀ + w ∧ c.m j ≤ Q ∧ ¬ c.q j ∣ G ∧ {i | i ∈ S ∧ c.v393366 G i j}.ncard ≤ Q) →
  ∃ a ∈ S, ∃ a' ∈ S, ∃ l ≤ T 10 Q, 0 < l ∧ a ≠ a' ∧ c.m a = c.m a' ∧
    w153461 ![c.q a, c.q a'] fun i => (f.pow l).pull (![c.q a, c.q a'] i)
def w052832 : Prop := ∀ (f : w463224 2) e A ψ, w369169 f e A ψ → IsRelPrime (A 0) (A 1) → 0 < e → (∃ H, w181940 A H ∧ ∀ i, H i ∣ (f.pow 2).v511422) ∨
  ∃ H, w036667 (3 * f.d) H ∧ (∀ y, eval y H = 0 ↔ eval (f.v987712 y) H = 0) ∧ ∀ k E, Prime E → E ∣ (f.pow k).v511422 → E ∣ H ∨ w562726 A E
def w506622 : Prop := ∀ e A H, w954675 e A → w181940 A H → LinearIndependent w687479 (w338389 A H) ∧ ¬ w153461 A (w338389 A H) ∧
  w954675 (2 * e + (H 0).totalDegree + (H 1).totalDegree - 3) (w338389 A H)
def w145103 : Prop := ∀ f n J (c : w201609 f n J) l a a' ψ H β, l ≤ J → a' ≤ 2 * J → a ≤ 2 * J → a ≠ a' → f.d ^ l + c.m a ≤ β →
  w369169 (f.pow l) (c.m a) ![c.q a, c.q a'] ψ → w181940 ![c.q a, c.q a'] H → (∀ i, H i ∣ (f.pow l).v511422) → ∃ G, w036667 (T 4 β) G ∧
    ∀ j ≤ 2 * J, v593690 0 (c.ι j) ![c.q a, c.q a'] → ¬ c.q j ∣ G → c.w568236 (T 8 β) (w338389 ![c.q a, c.q a'] H) j
def w811979 : Prop := ∀ f n J (c : w201609 f n J) l a a' β, 0 < l → a ≤ 2 * J → a' ≤ 2 * J → a ≠ a' → c.m a = c.m a' →
  f.d + l + c.m a ≤ β → T 90 β ≤ n → ¬ w153461 ![c.q a, c.q a'] fun i => (f.pow l).pull (![c.q a, c.q a'] i)
def w675701 : Prop := ∀ f n J (c : w201609 f n J) b j₀, f.d ≤ b → T 120 b ≤ n → j₀ + T 60 b ≤ 2 * J → ∃ i ≤ T 60 b, b < c.m (j₀ + i)
def w812088 : Prop := ∀ δ, 2 ≤ δ → ∃ n ≤ w731930 (T (220 * δ + 27) δ) 1, IsEmpty (w063846 δ n)
def w103633 : Prop := w459012 → w684183 → w675701 → w812088

end
end w456828.C
