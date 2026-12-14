module
public import Mathlib
public import P.M94302
public import P.M66090
public import P.M61540
public import P.M99969
public import P.M51752
public import P.M68337
public import P.M86854
public import P.M54448
public import P.M35601
public import P.M00839
public import P.M23421

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757

def w579128 (T : ℝ) : ℝ := T ^ (-((1 / 3 : ℝ) ^ 9))

structure w692662 (c : ℕ) (Θ T h Y η : ℝ) (n M : ℕ) : Prop where
  ge : 100 ≤ Θ
  pow_le : Θ ^ c ≤ T
  names : (M : ℝ) ≤ Θ
  eta : η⁻¹ ≤ Θ
  w370372 : n * Real.log Y ≤ Θ
  hT : Real.log (h * T) ≤ Θ
  w910063 : 0 < η
  w536597 : η ≤ 1 / 10000
  w917391 : 2 ≤ n

def w555039 (N₀ κ : ℕ) (T o : ℝ) : ℝ := Real.sqrt (N₀ * κ) * o + T ^ (-(9 / 10 : ℝ))

def w121314 (C : ℝ) (r N₀ κ : ℕ) (T o : ℝ) : ℝ := C * r ^ 2 * w555039 N₀ κ T o + T ^ (-(9 / 10 : ℝ))

def w927073 (C : ℝ) (r N₀ κ N' : ℕ) (T o : ℝ) : ℝ :=
  Real.sqrt N' * (w121314 C r N₀ κ T o + 2 * T ^ (-(9 / 10 : ℝ)))

def w094317 (C A : ℝ) (r N₀ κ : ℕ) (w938284 T o ε : ℝ) : ℝ :=
  C * (C * ε + w579128 T) + C * r ^ 2 * w555039 N₀ κ T o + w938284 ^ (-A)

def w459056 (C A : ℝ) (r N₀ κ : ℕ) (w938284 T o ε : ℝ) : ℝ := C * (w094317 C A r N₀ κ w938284 T o ε + w579128 T)

def w750049 (C A : ℝ) (r N₀ κ : ℕ) (w938284 T o δ : ℝ) : ℝ :=
  C * (C * (C * δ + w579128 T) + C * r ^ 2 * w555039 N₀ κ T o + w938284 ^ (-A) + w579128 T)

def w507534 (C A₁ : ℝ) (r N₀ κ : ℕ) (x T o : ℝ) : ℝ :=
  C * (C * r ^ 3 * Real.sqrt (x ^ (-A₁)) + C * r ^ 2 * w555039 N₀ κ T o + w579128 T + C / T + w579128 T)

def X₁ (C : ℝ) (n m r side : ℕ) (E ε : ℝ) : ℝ :=
  C * ((m + 1) / (r + 1)) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)

def w250094 (C : ℝ) (n : ℕ) (X : ℝ) : ℝ := C * (X + n ^ 2)

structure w109670 (C w201609 A A₁ cp : ℝ) (c : ℕ) (x η : ℝ) (n m r L side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' : ℕ)
    (k₀ : ℤ) (w700772 w938284 w172159 w750103 T h Y E ρ o ε U δ : ℝ) : Prop where
  w050245 : 1 ≤ x
  w487912 : 100 ≤ T
  w712866 : 1 ≤ h
  clog : c * Real.log (h * T) ≤ n / 100
  w840054 : c * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 20
  w067287 : 1 ≤ r
  w071357 : r < m
  w655783 : cp * m ≤ 3 * r
  w206267 : m ≤ n
  w670280 : x ^ (-A₁) ≤ 1 / 10
  w219194 : κ = ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊
  w721048 : k₀ ≤ 0
  w578742 : 1 ≤ N₀
  w847600 : w692662 c w700772 T h Y η n (L * (m + 1))
  w265841 : w700772 ^ 25 ≤ (N₀ * κ : ℕ)
  w880545 : ((N₀ * κ : ℕ) : ℝ) ≤ T ^ (1 / 2000 : ℝ)
  w069359 : side * Real.log 2 ≤ w700772
  w691323 : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ side
  w043711 : η ≤ (side * Real.log 2) ^ (-3 : ℝ)
  w318681 : ((N₀ * κ : ℕ) : ℝ) * (h * (L * (m + 1)) * (m * (side * Real.log 2)) + h * (L * (m + 1)) * E) ≤ h * T / 4
  w462804 : ρ ≤ w700772
  w421817 : ε ≤ 1 / 4
  w301840 : o ≤ T ^ (-(6 / 10 : ℝ))
  w883062 : T ^ (1 / 1000 : ℝ) / 10 ≤ U
  w185369 : U ≤ T ^ (1 / 1000 : ℝ) / 2
  w049611 : w692662 c w938284 T h Y η n (L * (r + 1) * N₀ * κ)
  w760271 : C ≤ w938284
  w111739 : (x ^ (-A₁))⁻¹ ≤ w938284
  side_eq : side ≤ eq' + 4 * n
  w289276 : (2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 ≤ 2 ^ side
  w737259 : side * Real.log 2 ≤ w938284
  w418145 : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ eq'
  w138376 : (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ 2 ^ eq'
  w150699 : (C / x ^ (-A₁)) ^ (2 * r) * T ^ c ≤ 2 ^ e₁
  w028921 : Y ^ n * (h * T) ^ c ≤ 2 ^ e₁
  R₁ : w700772 ^ C * (N₀ * κ : ℕ) ≤ w938284
  D₁ : h * (L * (r + 1) * N₀ * κ) * m * (side * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ) * X₁ C n m r side E ε ≤ h * T
  w953446 : w555039 N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ))
  w258453 : C * ε + w579128 T ≤ 1
  w630441 : T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - c * Real.log T
  w395182 : w692662 c w172159 T h Y η n (L * (r + 1) * N₀ * κ * (r + 1))
  w386685 : Real.exp (-(k₀ * η)) ≤ w172159
  w869817 : w172159 ^ (25 * C) ≤ N'
  N'_le : (N' : ℝ) ≤ T ^ (1 / 2000 : ℝ)
  w185822 : (2 : ℝ) ^ e₁ * T ^ 10 ≤ 2 ^ eq'
  w784650 : (2 : ℝ) ^ eq₂ * T ^ 10 ≤ 2 ^ eq'
  w829895 : (2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ e₁
  w323285 : (2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ eq₂
  w357791 : (2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ e₁'
  w234064 : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₃
  w345227 : eq' ≤ eq₂ + n
  w555199 : eq' * Real.log 2 ≤ w172159
  w487691 : η ≤ (eq' * Real.log 2) ^ (-3 : ℝ)
  R₂ : w938284 ^ C ≤ w172159
  D₂ : (N' : ℝ) * (h * (L * (r + 1) * N₀ * κ * (r + 1)) * m * (eq' * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ * (r + 1)) * w250094 C n (X₁ C n m r side E ε) + T ^ c) ≤ h * T / 2
  w391950 : w121314 C r N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ)) / 2
  w579234 : w094317 C A r N₀ κ w938284 T o ε ≤ 1 / 4
  w899517 : w094317 C A r N₀ κ w938284 T o ε * n * (eq' * Real.log 2) ^ 2 ≤ n ^ 2
  w148493 : T ^ (1 / 1000 : ℝ) / 5 ≤ U - side * Real.log 2 - C * n - 2 * c * Real.log T
  w341468 : (120 : ℝ) ≤ T ^ (1 / 100 : ℝ)
  w995895 : w692662 c w750103 T h Y η n (L * (r + 1) * N₀ * κ * N' * (r + 1))
  w868976 : Real.exp (-(k₀ * η)) ≤ w750103
  w075251 : (2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ eq₂
  w940899 : Y ^ n * (h * T) ^ c ≤ 2 ^ e₃
  w092319 : eq₂ * Real.log 2 ≤ w750103
  R₃ : w172159 ^ C * N' ≤ w750103
  D₃ : h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * w250094 C n (w250094 C n (X₁ C n m r side E ε)) ≤ h * T
  w845317 : (10 * (w172159 ^ C * N') + w750103 ^ C) ^ 2 ≤ N''
  w543188 : (N'' : ℝ) ≤ T
  w201994 : (N'' : ℝ) * (10 * (h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * w250094 C n (w250094 C n (X₁ C n m r side E ε)) + T ^ c)) ≤
      h * T ^ 2 / 10 ^ 9
  w846366 : w927073 C r N₀ κ N' T o ≤ T ^ (-(6 / 10 : ℝ))
  w965650 : w459056 C A r N₀ κ w938284 T o ε ≤ 1
  w211571 : T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - 3 * c * Real.log T
  w048356 : C * N' * (100 + w172159 ^ C) ≤ T ^ (1 / 100 : ℝ)
  w255784 : C * (w250094 C n (w250094 C n (X₁ C n m r side E ε)) + 1) ≤ w201609 * (E + n ^ 2)
  w075043 : C * Real.sqrt (r + 1) * Real.log T ≤ x
  w091161 : 10 * Real.sqrt N'' * (w927073 C r N₀ κ N' T o + T ^ (-(9 / 10 : ℝ))) ≤ T ^ (-(13 / 20 : ℝ))
  w944007 : C ^ 2 * (r + 1) ≤ w201609 * r
  w115089 : U / 2 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - C * r - 4 * c * Real.log T
  w838963 : 10 * w750049 C A r N₀ κ w938284 T o δ + w579128 T ≤ w201609 * δ + x ^ (-(A₁ / 3))
  w220300 : C * w507534 C A₁ r N₀ κ x T o + C * (C * N' * (C / T)) + w579128 T ≤ x ^ (-(A₁ / 3))
  w838945 : N'' * (10 * (C * N' * (100 + w172159 ^ C)) + 300) ≤ T ^ (1 / 100 : ℝ)
  w523170 : 10 * N'' * (C * N' * (C / T)) ≤ T ^ (-(1 / 2 : ℝ))
  w666352 : 10 * w459056 C A r N₀ κ w938284 T o ε + w579128 T ≤ w201609 * ε + x ^ (-(A₁ / 3))

theorem w692662.w221606 {c : ℕ} {Θ T h Y η : ℝ} {n M : ℕ} (hS : w361931.w692662 c Θ T h Y η n M) :
    w692662 c Θ T h Y η n M :=
  ⟨hS.ge, hS.pow_le, hS.names, hS.eta, hS.w370372, hS.hT, hS.w910063, hS.w536597, hS.w917391⟩

theorem w441223 : ∀ C : ℝ, 1 ≤ C → ∀ cp : ℝ, 0 < cp → ∃ w201609 : ℝ, 1 ≤ w201609 ∧
    ∀ ϑ A₁ : ℝ, 0 < ϑ → 20 ≤ A₁ → ∀ c₀ : ℕ, ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ), c₀ ≤ c ∧ ∀ B : ℝ, ∃ x₀ : ℝ, 1 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-(4 : ℝ)) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m : ℕ, cp * n ≤ m → m ≤ n →
    ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ x ^ a → ∀ side : ℕ, n * Real.log x ^ 3 ≤ side → (side : ℝ) ≤ 2 * n * Real.log x ^ 3 →
    ∃ (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (w700772 w938284 w172159 w750103 : ℝ),
      1 ≤ N₀ * κ * N' * N'' ∧ ((N₀ * κ * N' * N'' : ℕ) : ℝ) ≤ x ^ a' ∧ e₃ ≤ eq₂ ∧ eq₂ ≤ side ∧
      (side : ℝ) - eq₂ ≤ w201609 * n ∧ (eq₂ : ℝ) - e₃ ≤ w201609 * n ∧
    ∀ T h Y E ρ o ε U δ : ℝ, x ^ c ≤ T → T ^ c ≤ h → c * Real.log (h * T) ≤ B * Real.log x →
      Real.log Y ≤ B * Real.log x → 1 ≤ Y → 0 ≤ E → E ≤ (n : ℝ) ^ 3 → ρ ≤ x ^ a →
      0 ≤ o → o ≤ T ^ (-(7 / 10 : ℝ)) → 0 ≤ ε → ε ≤ (n : ℝ) ^ (-(2 : ℝ)) → 0 ≤ δ →
      T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ T ^ (1 / 1000 : ℝ) / 2 →
      w109670 C w201609 (A₁ + 4) A₁ cp c₀ x η n m ⌊cp * m / 2⌋₊ L side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N''
        ⌊Real.log (x ^ (-A₁)) / η⌋ w700772 w938284 w172159 w750103 T h Y E ρ o ε U δ := by
  intro C hC cp hcp
  have w148024 : (0 : ℝ) ≤ w361931.w905775 C := Nat.cast_nonneg _
  have w251887 : 0 ≤ 100 * C ^ 4 * (1 + 1 / cp) := by positivity
  refine ⟨w361931.v325187 C cp, by unfold w361931.v325187; linarith, ?_⟩
  intro ϑ A₁ w370961 hA₁ c₀ a
  obtain ⟨w803473, w832024⟩ := w361931.w194698 C cp ϑ A₁ a c₀
  obtain ⟨w260053, w191086⟩ := w361931.v543035 C cp ϑ A₁ a c₀
  obtain ⟨w519071, w894365⟩ := w361931.w802566 C cp ϑ A₁ a c₀
  obtain ⟨w310178, w120892⟩ := w361931.w800469 C cp ϑ A₁ a c₀
  obtain ⟨w149075, w576694⟩ := w361931.w464493 C cp ϑ A₁ a c₀
  obtain ⟨w390509, w013744⟩ := w361931.w755878 C cp ϑ A₁ a c₀
  obtain ⟨w417343, w068906⟩ := w361931.w519377 C cp ϑ A₁ a c₀
  obtain ⟨w767938, w106278⟩ := w361931.w925978 C cp ϑ A₁ a c₀
  obtain ⟨w965913, w120940⟩ := w361931.w172741 C cp ϑ A₁ a c₀
  obtain ⟨w662108, w732192⟩ := w361931.w379976 C cp ϑ A₁ a c₀
  obtain ⟨w809740, w077158⟩ := w361931.w123161 C cp ϑ A₁ a
  refine ⟨w361931.w656684 C A₁ a, c₀ + w803473 + w260053 + w519071 + w310178 + w149075 + w390509 + w417343 + w767938 + w965913 + w662108, by omega, ?_⟩
  intro B
  obtain ⟨w704462, w881861⟩ := w832024 (c₀ + w803473 + w260053 + w519071 + w310178 + w149075 + w390509 + w417343 + w767938 + w965913 + w662108) (by omega) B
  obtain ⟨w133075, w031489⟩ := w191086 (c₀ + w803473 + w260053 + w519071 + w310178 + w149075 + w390509 + w417343 + w767938 + w965913 + w662108) (by omega) B
  obtain ⟨w431896, w135276⟩ := w894365 (c₀ + w803473 + w260053 + w519071 + w310178 + w149075 + w390509 + w417343 + w767938 + w965913 + w662108) (by omega) B
  obtain ⟨w588506, w104504⟩ := w120892 (c₀ + w803473 + w260053 + w519071 + w310178 + w149075 + w390509 + w417343 + w767938 + w965913 + w662108) (by omega) B
  obtain ⟨w605844, w969490⟩ := w576694 (c₀ + w803473 + w260053 + w519071 + w310178 + w149075 + w390509 + w417343 + w767938 + w965913 + w662108) (by omega) B
  obtain ⟨w246551, w157124⟩ := w013744 (c₀ + w803473 + w260053 + w519071 + w310178 + w149075 + w390509 + w417343 + w767938 + w965913 + w662108) (by omega) B
  obtain ⟨w429570, w352705⟩ := w068906 (c₀ + w803473 + w260053 + w519071 + w310178 + w149075 + w390509 + w417343 + w767938 + w965913 + w662108) (by omega) B
  obtain ⟨w552593, w459910⟩ := w106278 (c₀ + w803473 + w260053 + w519071 + w310178 + w149075 + w390509 + w417343 + w767938 + w965913 + w662108) (by omega) B
  obtain ⟨w252815, w828089⟩ := w120940 (c₀ + w803473 + w260053 + w519071 + w310178 + w149075 + w390509 + w417343 + w767938 + w965913 + w662108) (by omega) B
  obtain ⟨w193741, w466170⟩ := w732192 (c₀ + w803473 + w260053 + w519071 + w310178 + w149075 + w390509 + w417343 + w767938 + w965913 + w662108) (by omega) B
  refine ⟨1 + |w809740| + |w704462| + |w133075| + |w431896| + |w588506| + |w605844| + |w246551| + |w429570| + |w552593| + |w252815| + |w193741|, ?_, ?_⟩
  · linarith [abs_nonneg w809740, abs_nonneg w704462, abs_nonneg w133075, abs_nonneg w431896, abs_nonneg w588506, abs_nonneg w605844, abs_nonneg w246551, abs_nonneg w429570, abs_nonneg w552593, abs_nonneg w252815, abs_nonneg w193741]
  intro x hx η hη₁ hη₂ n hn₁ hn₂ m hm₁ hm₂ L hL₁ hL₂ side hs₁ hs₂
  have habs : ∀ y : ℝ, 0 ≤ |y| := fun y => abs_nonneg y
  have hx' : 1 + |w809740| + |w704462| + |w133075| + |w431896| + |w588506| + |w605844| + |w246551| + |w429570| + |w552593| + |w252815| + |w193741| ≤ x := hx
  have hx1 : 1 ≤ x := by linarith [habs w809740, habs w704462, habs w133075, habs w431896, habs w588506, habs w605844, habs w246551, habs w429570, habs w552593, habs w252815, habs w193741]
  have H0 : w361931.w535905 C cp ϑ A₁ a x η n m L side :=
    ⟨hC, hcp, w370961, hA₁, hx1, hη₁, hη₂, hn₁, hn₂, hm₁, hm₂, hL₁, hL₂, hs₁, hs₂⟩
  obtain ⟨hP1, hP2⟩ := w077158 x (by linarith [le_abs_self w809740, habs w809740, habs w704462, habs w133075, habs w431896, habs w588506, habs w605844, habs w246551, habs w429570, habs w552593, habs w252815, habs w193741]) η n m L side H0
  refine ⟨w361931.v989661 a x, w361931.w927159 A₁ x, w361931.v551004 C A₁ a x, w361931.w570428 C A₁ a x, side - 4 * n,
    side - 4 * n - w361931.w905775 C * n, side - 4 * n - w361931.w905775 C * n - n, side - 4 * n - n,
    side - 4 * n - w361931.w905775 C * n - n - n, w361931.w999873 a x, w361931.w897044 C A₁ a x, w361931.w545642 C A₁ a x,
    w361931.w747401 C A₁ a x, hP1, hP2, ?_, ?_, ?_, ?_, ?_⟩
  · generalize w361931.w905775 C * n = k
    omega
  · omega
  · have hle : side ≤ side - 4 * n - n + 5 * n := by omega
    have hle' : (side : ℝ) ≤ ((side - 4 * n - n : ℕ) : ℝ) + 5 * n := by exact_mod_cast hle
    have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hcf : (5 : ℝ) ≤ w361931.v325187 C cp := by unfold w361931.v325187; linarith
    nlinarith
  · have hle : side - 4 * n - n ≤ side - 4 * n - w361931.w905775 C * n - n - n + (w361931.w905775 C * n + n) := by
      generalize w361931.w905775 C * n = k
      omega
    have hle' : ((side - 4 * n - n : ℕ) : ℝ) ≤ ((side - 4 * n - w361931.w905775 C * n - n - n : ℕ) : ℝ) +
        (w361931.w905775 C * n + n) := by exact_mod_cast hle
    have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hcf : (w361931.w905775 C : ℝ) + 1 ≤ w361931.v325187 C cp := by unfold w361931.v325187; linarith
    nlinarith
  intro T h Y E ρ o ε U δ hT hh w646872 hY w019538 w636585 hE hρ w868186 ho hε₀ hε hδ hU₁ hU₂
  have W : w361931.w755983 C cp A₁ a x η n m side (w361931.v325187 C cp) (A₁ + 4) ⌊cp * m / 2⌋₊
      ⌊Real.log (x ^ (-A₁)) / η⌋ (w361931.v989661 a x) (w361931.w927159 A₁ x) (w361931.v551004 C A₁ a x)
      (w361931.w570428 C A₁ a x) (side - 4 * n) (side - 4 * n - w361931.w905775 C * n)
      (side - 4 * n - w361931.w905775 C * n - n) (side - 4 * n - n) (side - 4 * n - w361931.w905775 C * n - n - n)
      (w361931.w999873 a x) (w361931.w897044 C A₁ a x) (w361931.w545642 C A₁ a x) (w361931.w747401 C A₁ a x) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have w119303 : w361931.w071001 (c₀ + w803473 + w260053 + w519071 + w310178 + w149075 + w390509 + w417343 + w767938 + w965913 + w662108) B x a n T h Y E ρ o ε U δ :=
    ⟨hT, hh, w646872, hY, w019538, w636585, hE, hρ, w868186, ho, hε₀, hε, hδ, hU₁, hU₂⟩
  have hle : ∀ y : ℝ, y ≤ 1 + |w809740| + |w704462| + |w133075| + |w431896| + |w588506| + |w605844| + |w246551| + |w429570| + |w552593| + |w252815| + |w193741| → y ≤ x := fun y hy => hy.trans hx'
  clear hx
  obtain ⟨w386151, w590348, w494368, w867055, w885532, w206970, w425956, w441943, w200384, w331113, w532370, w328821, w085487, w759272, w723318, w898424, w669971, w386403, w661172, w555864, w411509, w072728⟩ := w881861 x (hle _ (by linarith [habs w809740, habs w704462, habs w133075, habs w431896, habs w588506, habs w605844, habs w246551, habs w429570, habs w552593, habs w252815, habs w193741, le_abs_self w704462])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ w119303
  obtain ⟨w436893, w284748, w145600, w277773⟩ := w031489 x (hle _ (by linarith [habs w809740, habs w704462, habs w133075, habs w431896, habs w588506, habs w605844, habs w246551, habs w429570, habs w552593, habs w252815, habs w193741, le_abs_self w133075])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ w119303
  obtain ⟨w974768, w173137, w607676, w762563, w634452, w376495, w612335, w356798, w603594, w364087, w509861, w225430, w954842, w043960⟩ := w135276 x (hle _ (by linarith [habs w809740, habs w704462, habs w133075, habs w431896, habs w588506, habs w605844, habs w246551, habs w429570, habs w552593, habs w252815, habs w193741, le_abs_self w431896])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ w119303
  obtain ⟨w566795, w437671, w727195, w608640, w552933, w205121, w391180, w998984, w531833⟩ := w104504 x (hle _ (by linarith [habs w809740, habs w704462, habs w133075, habs w431896, habs w588506, habs w605844, habs w246551, habs w429570, habs w552593, habs w252815, habs w193741, le_abs_self w588506])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ w119303
  obtain ⟨w841608, w613248, w919773, w140946, w411409, w515528, w350034, w218553, w587073⟩ := w969490 x (hle _ (by linarith [habs w809740, habs w704462, habs w133075, habs w431896, habs w588506, habs w605844, habs w246551, habs w429570, habs w552593, habs w252815, habs w193741, le_abs_self w605844])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ w119303
  obtain ⟨w683643, w920201, w063675, w179516, w242719, w613965, w011462, w187901⟩ := w157124 x (hle _ (by linarith [habs w809740, habs w704462, habs w133075, habs w431896, habs w588506, habs w605844, habs w246551, habs w429570, habs w552593, habs w252815, habs w193741, le_abs_self w246551])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ w119303
  obtain ⟨w137819, w102942, w690291⟩ := w352705 x (hle _ (by linarith [habs w809740, habs w704462, habs w133075, habs w431896, habs w588506, habs w605844, habs w246551, habs w429570, habs w552593, habs w252815, habs w193741, le_abs_self w429570])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ w119303
  obtain ⟨w967408, w473919, w540042, w257224, w337001⟩ := w459910 x (hle _ (by linarith [habs w809740, habs w704462, habs w133075, habs w431896, habs w588506, habs w605844, habs w246551, habs w429570, habs w552593, habs w252815, habs w193741, le_abs_self w552593])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ w119303
  obtain ⟨w561100, w019717, w816121, w268166⟩ := w828089 x (hle _ (by linarith [habs w809740, habs w704462, habs w133075, habs w431896, habs w588506, habs w605844, habs w246551, habs w429570, habs w552593, habs w252815, habs w193741, le_abs_self w252815])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ w119303
  obtain ⟨w641235, w865889, w796918, w586097, w599042, w803789⟩ := w466170 x (hle _ (by linarith [habs w809740, habs w704462, habs w133075, habs w431896, habs w588506, habs w605844, habs w246551, habs w429570, habs w552593, habs w252815, habs w193741, le_abs_self w193741])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ w119303

  exact
    { w050245 := w386151
      w487912 := w590348
      w712866 := w494368
      clog := w867055
      w840054 := w885532
      w067287 := w206970
      w071357 := w425956
      w655783 := w441943
      w206267 := w200384
      w670280 := w331113
      w219194 := w532370
      w721048 := w328821
      w578742 := w085487
      w847600 := w692662.w221606 w436893
      w265841 := w974768
      w880545 := w683643
      w069359 := w173137
      w691323 := w566795
      w043711 := w437671
      w318681 := w179516
      w462804 := w759272
      w421817 := w723318
      w301840 := w898424
      w883062 := w669971
      w185369 := w386403
      w049611 := w692662.w221606 w284748
      w760271 := w607676
      w111739 := w762563
      side_eq := w727195
      w289276 := w608640
      w737259 := w634452
      w418145 := w552933
      w138376 := w205121
      w150699 := w391180
      w028921 := w998984
      R₁ := w376495
      D₁ := w242719
      w953446 := w561100
      w258453 := w661172
      w630441 := w967408
      w395182 := w692662.w221606 w145600
      w386685 := w612335
      w869817 := w356798
      N'_le := w920201
      w185822 := w841608
      w784650 := w613248
      w829895 := w919773
      w323285 := w140946
      w357791 := w411409
      w234064 := w515528
      w345227 := w350034
      w555199 := w603594
      w487691 := w531833
      R₂ := w364087
      D₂ := w137819
      w391950 := w019717
      w579234 := w641235
      w899517 := w865889
      w148493 := w473919
      w341468 := w555864
      w995895 := w692662.w221606 w277773
      w868976 := w509861
      w075251 := w218553
      w940899 := w587073
      w092319 := w225430
      R₃ := w954842
      D₃ := w102942
      w845317 := w043960
      w543188 := w063675
      w201994 := w690291
      w846366 := w816121
      w965650 := w796918
      w211571 := w540042
      w048356 := w613965
      w255784 := w337001
      w075043 := w072728
      w091161 := w268166
      w944007 := w411509
      w115089 := w257224
      w838963 := w599042
      w220300 := w803789
      w838945 := w011462
      w523170 := w187901
      w666352 := w586097 }

end w920300.v599355.w148757
