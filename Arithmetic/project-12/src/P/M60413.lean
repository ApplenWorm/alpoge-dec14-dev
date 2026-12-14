import P.M53980

noncomputable section
namespace w439130.w559789
open w439130.w469703 w439130.w057554 Polynomial Equiv

def w262820 (k : Type) [Field k] : Prop := ∀ (u : Fin 4 → k[X]) (m : k[X]) (d r : ℕ), ∑ i, u i = 0 →
  (∀ i, u i ≠ 0) → (∀ i j, i ≠ j → u i + u j ≠ 0) → (∀ π, Irreducible π → ∃ i, ¬ π ∣ u i) → 0 < d →
  (∃ i, (u i).natDegree = d) → (∀ i, (u i).natDegree = d ∨
    ((u i).natDegree < d ∧ (u i).natDegree + 7 ≤ d + r)) → m ≠ 0 →
  (∀ i π, Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m) → 14 ≤ m.natDegree + r
def w216952 : Prop := ∀ (k : Type) [Field k] [CharZero k], w262820 k

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F)
variable (K) in
def w985607 (P : Fin 4 → ℤ → Prop) : Prop := ∀ v, w877358 K v → (∃ t, w875373 (v t) = 1) → ∀ i, P i (v121985 v u i)
def w731249 (k : Fin 4 → ℕ) : Prop := (∀ i, Odd (k i)) ∧ ∑ i, (1 : ℚ) / k i < 2 ∧ ∀ σ : Perm (Fin 4),
  (1 : ℚ) / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) < 1 ∨
  (1 : ℚ) / k (σ 2) + 1 / k (σ 3) + 1 / Nat.lcm (k (σ 0)) (k (σ 1)) < 1
def w843039 (v : Valuation F Γ) : Prop := w877358 K v ∧ (∃ t, w875373 (v t) ≠ 0) ∧ ∃ (n r : Fin 4 → ℚ) (κ : K), κ ≠ 0 ∧
  (∃ i j, r i ≠ r j) ∧ (∀ i j, i ≠ j → n i + n j ≠ 0) ∧ ∀ i, n i ≠ 0 ∧ padicValRat 2 (n i) = 0 ∧
    v (u i - n i) < 1 ∧ v (v407895 D (u i) - algebraMap K F (κ * r i)) < 1
variable {D} (S : v895175 2 K F D) (q0 : F → F) (q : S.Dir → F → F)
def w492574 : Prop := ∃ i j, S.w579066 (u i) = n746359 S.w579066 u ∧ ∀ c : K, ¬ S.w579066 (u j / u i - algebraMap K F c) < 1
def v739766 (d : S.Dir) : ℤ := w875373 (w492462 D (S.w d) (S.δ d) u)
def Sub : Prop := ∃ f : S.Dir → ℤ, f.support.Finite ∧ (∀ d, v739766 u S d ≤ f d) ∧ ∑ᶠ d, f d ≤ 0
def Flat : Prop := ∀ d, v739766 u S d = 0
def w830753 (I : Set (Fin 4)) : Prop := Flat u S ∧ ∀ k d, (k ∈ I → w733006 D (S.w d) (S.δ d) (q d) u k = w492462 D S.w579066 S.δ0 u) ∧
  (k ∉ I → ∃ Y, w875373 Y = 0 ∧ w733006 D (S.w d) (S.δ d) (q d) u k ≤ Y ∧ Y < w492462 D S.w579066 S.δ0 u)
end

def w775528 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F), w897359 D u → P D u
def w941030 : Prop := w775528 fun {K _} _ _ _ D u => w493529 D → w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ k, w731249 k → ¬ w985607 K u fun i e => (k i : ℤ) ∣ e
def w068118 : Prop := w775528 fun {K _} _ _ _ D u => w493529 D → w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, ¬ w843039 D u v

def Val (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) →
    Valuation F Γ → (F → F) → (F → F) → Prop) : Prop :=
  w775528 fun D u => ∀ w δ q, w 2 < 1 → v090508 2 w δ → w702175 w δ q → P D u w δ q
def v783589 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    (S : v895175 2 K F D) → (F → F) → (S.Dir → F → F) → Prop) : Prop :=
  w775528 fun {K F} _ _ _ D u => ∀ (S : v895175 2 K F D) q0 q, (∃ t, w198150 S t) → w702175 S.w579066 S.δ0 q0 →
    (∀ d, w702175 (S.w d) (S.δ d) (q d)) → P u S q0 q
def w608355 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) {B : Set F},
    w280684 D B (fun δ q => w606219 D δ q u) → Prop) : Prop :=
  w775528 fun {K _} _ _ _ D u => w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, v929462 u ⊆ B →
    ∀ C : w280684 D B (fun δ q => w606219 D δ q u), P u C

def w589376 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (D : Derivation K (RatFunc K) (RatFunc K))
  (S : v895175 2 K (RatFunc K) D), D RatFunc.X = 1 → S.v801307 → (∃ t, w198150 S t) ∧ ∀ d, ∃ t, w476491 (S.w d) t
def w546351 : Prop := w775528 fun {_ F} _ _ _ _ _ => ∀ (w : Valuation F Γ) δ t, w 2 < 1 → v090508 2 w δ → w476491 w t →
  ∃ q, w702175 w δ q
def v602443 : Prop := Val fun D _ w δ q => ∀ g h g', g ≠ 0 → h ≠ 0 → g' ≠ 0 →
  w (v489398 D δ q (g * g') h - v489398 D δ q g h - v489398 D δ q g' h) ≤ w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2 ∧
  w (v489398 D δ q (-1) h - v407895 D h ^ 2) ≤ w 2 * w (v407895 D h) ^ 2 ∧
  w (v489398 D δ q h h - v407895 D h ^ 2) ≤ w 2 * w (v407895 D h) ^ 2 ∧ (w h ≤ 1 → w (1 + h) = 1 →
    w ((1 + h) ^ 2 * v489398 D δ q g (1 + h) - h ^ 2 * v489398 D δ q g h - h * v407895 D g * (v407895 D h - v407895 D g)) ≤
      w 2 * max (w (w403562 D δ g (1 + h))) (w (v407895 D g)) * w (v407895 D g))
def v870906 : Prop := Val fun D u w δ q => w (u 3) = n746359 w u →
  w (u 1 * w403562 D δ (u 1 / u 3) (u 2 / u 3) + u 0 * w403562 D δ (u 0 / u 3) (u 2 / u 3)) ≤ w (u 3 * v407895 D (u 2 / u 3)) ∧
  w (u 1 ^ 2 * v674267 D δ q u + u 0 ^ 2 * v674267 D δ q (u ∘ swap 0 1) - u 0 * u 1 * v407895 D (u 2 / u 3) * w868153 D u) ≤
    w 2 * max (max (w (u 1) * size D w δ (u 1 / u 3) (u 2 / u 3)) (w (u 0) * size D w δ (u 0 / u 3) (u 2 / u 3)))
      (w (u 3 * v407895 D (u 2 / u 3))) ^ 2
def w648018 : Prop := v783589 fun {_ _} _ _ _ {D} _ S q0 q => ∀ d g h, g ≠ 0 → h ≠ 0 →
  S.w579066 (v489398 D (S.δ d) (q d) g h - v489398 D S.δ0 q0 g h) ≤ S.w579066 2 * size D S.w579066 S.δ0 g h ^ 2
def v652425 : Prop := Val fun D u w δ _ => w492462 D w δ u ≠ 0 ∧ (∀ σ : Perm (Fin 4), w492462 D w δ (u ∘ σ) = w492462 D w δ u) ∧
  (o153732 D w u < f670928 D w u → w492462 D w δ u = w450672 D w δ u)
def v108580 : Prop := v783589 fun {_ _} _ _ _ {D} u S _ _ => ∀ d, w553964 (w492462 D (S.w d) (S.δ d) u) = w553964 (w492462 D S.w579066 S.δ0 u)
def w558669 : Prop := Val fun D u w δ q => (∀ k, ∃ (σ : Perm (Fin 4)) (E : _), σ 0 = k ∧ w293445 D w δ q (u ∘ σ) E) ∧
  ∀ E, w293445 D w δ q u E → v885041 w u E ≤ w492462 D w δ u ∧ ∀ (σ : Perm (Fin 4)) E', σ 0 = 0 → w293445 D w δ q (u ∘ σ) E' →
    v885041 w u (E - E') ≤ w 2 ^ 49 * w492462 D w δ u
def v942538 : Prop := v783589 fun {_ _} _ _ _ {D} u S q0 q => ∀ d (σ : Perm (Fin 4)) E E', σ 0 = 0 →
  w293445 D S.w579066 S.δ0 q0 u E → w293445 D (S.w d) (S.δ d) (q d) (u ∘ σ) E' →
  v885041 S.w579066 u (E - E') ≤ S.w579066 2 ^ 49 * w492462 D S.w579066 S.δ0 u
def w277112 : Prop := Val fun D u w δ q => w135607 D w δ q u → o153732 D w u < f670928 D w u →
  o153732 D w u < v081207 w u ^ 2 * f670928 D w u ∧ (¬ w623087 D w u → v081207 w u < 1 ∧ w492462 D w δ u = (v081207 w u * f670928 D w u) ^ 14) ∧
  (w623087 D w u → w492462 D w δ u = (v081207 w u * f670928 D w u) ^ 6 * w541482 D w δ u ^ 8 ∧ w541482 D w δ u < v081207 w u * f670928 D w u ∧
    (f670928 D w u * o153732 D w u) ^ 7 < w492462 D w δ u ∧
    ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5) ^ 7 < w492462 D w δ u)
def w335885 : Prop := v783589 fun {_ _} _ _ _ {D} u S q0 _ => ¬ w135607 D S.w579066 S.δ0 q0 u → Sub u S
def w889121 : Prop := v783589 fun {_ _} _ _ _ {D} u S q0 _ => w135607 D S.w579066 S.δ0 q0 u → ¬ w381277 D S.w579066 u → ¬ w831674 S.w579066 u →
  Sub u S ∧ (Flat u S → (∀ d, ¬ w381277 D (S.w d) u) ∧ (w492574 u S → ∀ d i j k l, i ≠ j → k ≠ l →
    S.w d (u i + u j) = S.w d (u k + u l)))
def w404534 : Prop := v783589 fun {_ _} _ _ _ {D} u S q0 _ => w135607 D S.w579066 S.δ0 q0 u → ¬ w381277 D S.w579066 u → w831674 S.w579066 u →
  Sub u S ∧ (Flat u S → ∀ d, ¬ w381277 D (S.w d) u)
def w778987 : Prop := v783589 fun {K F} _ _ _ {D} u S q0 _ => w135607 D S.w579066 S.δ0 q0 u → o153732 D S.w579066 u < f670928 D S.w579066 u →
  Sub u S ∧ (Flat u S → S.w579066 (u 0) = S.w579066 (u 1) → S.w579066 (u 0) < n746359 S.w579066 u →
    (∀ c : K, ¬ S.w579066 (u 0 / u 1 - algebraMap K F c) < 1) →
    ∀ d, w875373 (S.w d (v407895 D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2)) = 0)
def w825791 : Prop := v783589 fun {_ _} _ _ _ {D} u S _ q => ∀ d B, v929462 u ⊆ B → (S.v810589 B d → 0 ≤ v739766 u S d) ∧
  (w464291 S (q d) B d → ∀ k, 0 ≤ w875373 (w733006 D (S.w d) (S.δ d) (q d) u k))
def w883844 : Prop := w775528 fun {K _} _ _ _ D u => ∀ w δ v (n e a : ℤ), w877358 K v → 0 ≤ e → 0 ≤ a →
  (∀ g, D g ≠ 0 → (0 ≤ w875373 (v g) → n ≤ w875373 (v (D g))) ∧ n - e ≤ w875373 (v (D g)) - w875373 (v g)) → (∀ g, v (δ g) ≤ v g) →
  (∀ i, v121985 v u i = 0 ∨ a ≤ v121985 v u i) → (∀ g ∈ w982453 D δ u, w875373 (w g) = w875373 (v g) ∧ (w g ≤ 1 → v g ≤ 1)) →
  98 * n - 14 * max (7 * e - a) 0 ≤ w875373 (w492462 D w δ u)
def w913223 : Prop := v783589 fun {K _} _ _ _ {D} u S _ q => w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d k,
  w910758 S (q d) (w606219 D (S.δ d) (q d) u) d → w733006 D (S.w d) (S.δ d) (q d) u k ≠ 0 →
  0 ≤ w875373 (w733006 D (S.w d) (S.δ d) (q d) u k) ∧
  (w875373 (w733006 D (S.w d) (S.δ d) (q d) u k) = 0 → ∀ i, 7 ∣ v121985 (S.w d) u i)
def w156162 : Prop := w775528 fun D u => ∀ w w' δ q, ((∀ g ∈ w982453 D δ u, (w g ≤ 1 ↔ w' g ≤ 1)) →
    ∃ g ∈ w982453 D δ u, w492462 D w δ u = w g ∧ w492462 D w' δ u = w' g) ∧ w982453 D δ u ⊆ w606219 D δ q u ∧
  ((∀ g ∈ w606219 D δ q u, (w g ≤ 1 ↔ w' g ≤ 1)) → ∀ k,
    (w733006 D w δ q u k = 0 ∧ w733006 D w' δ q u k = 0) ∨ ∃ g ∈ w606219 D δ q u, w733006 D w δ q u k = w g ∧ w733006 D w' δ q u k = w' g)
def w635590 : Prop := v783589 fun u S _ _ => Sub u S
def w950006 : Prop := w775528 fun {K F} _ _ _ D _ => ∀ (S : v895175 2 K F D) X (g : F) (r : ℕ) (c : Fin r → K) (k : Fin r → ℕ) (l : ℕ),
  w505239 S X → S.w579066 g = 1 → (∀ a : K, ¬ S.w579066 (g - algebraMap K F a) < 1) → (∀ i, Odd (k i)) → Odd l →
  (∀ i, S.w579066 (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.w579066 (algebraMap K F (c i - c j)) = 1) → 0 < r →
  (∀ d, d ∉ X → (w875373 (S.w d g) < 0 → (l : ℤ) ∣ w875373 (S.w d g)) ∧ ∀ i, 0 < w875373 (S.w d (g - algebraMap K F (c i))) →
    (k i : ℤ) ∣ w875373 (S.w d (g - algebraMap K F (c i)))) → (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l
def w924343 : Prop := v783589 fun {_ _} _ _ _ {D} u S _ q => ∀ I, I.Nonempty → w830753 u S q I → w492574 u S →
  (∀ d, f670928 D (S.w d) u ≤ f670928 D S.w579066 u) → ∃ σ : Perm (Fin 4), o153732 D S.w579066 (u ∘ σ) < f670928 D S.w579066 u ∧
    (I = Set.univ ∨ I = {σ 0, σ 1})
def v294081 : Prop := Val fun {K _} _ _ _ D u w δ q => ∀ v, w843039 D u v → w494574 2 K (w606219 D δ q u) w δ v →
  ∃ k, w 2 ^ 49 * w492462 D w δ u < w733006 D w δ q u k

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) {B : Set F}
  (C : w280684 D B fun δ q => w606219 D δ q u)
def v445937 (k : Fin 4 → ℕ) : Prop := ∀ x d, w910758 (C.S x) (C.q x d) (w606219 D ((C.S x).δ d) (C.q x d) u) d →
  ∀ i, (k i : ℤ) ∣ v121985 ((C.S x).w d) u i
def w020247 (I : Set (Fin 4)) : Prop := (∃ X, ∀ x, w492462 D (C.S x).w579066 (C.S x).δ0 u = X) ∧ ∀ x, w830753 u (C.S x) (C.q x) I
end

def w784141 : Prop := w608355 fun {_ _} _ _ _ {D} u {_} C => (∃ I, w020247 u C I) ∧ (v445937 u C (fun _ => 7) ∨ ∀ x d k,
  w733006 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u k ≤ (C.S x).w d 2 ^ 49 * w492462 D ((C.S x).w d) ((C.S x).δ d) u)
def w159059 : Prop := w608355 fun {_ _} _ _ _ {D} u {_} C => ∀ I, I.Nonempty → w020247 u C I → ∃ (σ : Perm (Fin 4)) (x : _),
  w492574 u (C.S x) ∧ o153732 D (C.S x).w579066 (u ∘ σ) < f670928 D (C.S x).w579066 u ∧ (I = Set.univ ∨ I = {σ 0, σ 1})
def w647518 : Prop := w608355 fun {_ _} _ _ _ {D} u {_} C => w020247 u C Set.univ → ∀ (σ : Perm (Fin 4)) x,
  w492574 u (C.S x) → ¬ o153732 D (C.S x).w579066 (u ∘ σ) < f670928 D (C.S x).w579066 u
def w418697 : Prop := w608355 fun {_ _} _ _ _ {D} u {_} C => ∀ (σ : Perm (Fin 4)) x, w020247 u C {σ 0, σ 1} →
  w492574 u (C.S x) → ¬ o153732 D (C.S x).w579066 (u ∘ σ) < f670928 D (C.S x).w579066 u
def w228040 : Prop := w608355 fun {_ _} _ _ _ {D} u {_} C => w020247 u C ∅ → (∃ x, ¬ w381277 D (C.S x).w579066 u) →
  ∀ k, w731249 k → ¬ v445937 u C k
def w286344 : Prop := w608355 fun {_ _} _ _ _ {D} u {_} C => w020247 u C ∅ → (∀ x, w381277 D (C.S x).w579066 u) →
  ∀ k, w731249 k → ¬ v445937 u C k

def w851393 : Prop := w546351 ∧ v602443 ∧ v870906 ∧ w648018
def Loc : Prop := w851393 ∧ v652425 ∧ v108580 ∧ w558669 ∧ v942538 ∧ w277112
def w176095 : Prop := Loc ∧ w335885 ∧ w889121 ∧ w404534 ∧ w778987 ∧ w635590 ∧ w825791 ∧ w883844 ∧ w913223 ∧ w156162
def w052174 : Prop := v602443 → v870906
def w466008 : Prop := w851393 → v652425
def w448204 : Prop := w851393 → v652425 → v108580
def w419456 : Prop := w851393 → v652425 → w558669
def w622630 : Prop := w851393 → v652425 → w558669 → v942538
def w709921 : Prop := w851393 → v652425 → w277112
def w518447 : Prop := v652425 → w335885 → w889121 → w404534 → w778987 → w635590
def w035431 : Prop := v084879 → w589376 → w176095 → w262820 (PadicAlgCl 2)
def w101302 : Prop := w262820 (PadicAlgCl 2) → w216952
def w434137 : Prop := w784141 → w159059 → w647518 → w418697 → w228040 → w286344 → w156162 → v294081 → w941030 ∧ w068118
def w715914 : Prop := Loc → w335885
def w068199 : Prop := Loc → w889121
def w202038 : Prop := Loc → w404534
def w815293 : Prop := Loc → w778987
def w927513 : Prop := Loc → w924343
def w028886 : Prop := Loc → v294081
def w688820 : Prop := w176095 → w784141
def w271748 : Prop := w176095 → w924343 → w159059
def w365096 : Prop := w176095 → w647518
def w183809 : Prop := w176095 → w418697
def w943127 : Prop := w176095 → w950006 → w228040
def w695869 : Prop := w176095 → w950006 → w286344

theorem w846923 (l : v084879) (a1 : w589376) (a2 : w546351) (a3 : v602443) (w560602 : w052174) (w531508 : w648018) (w747348 : w466008)
    (w583709 : w448204) (w462446 : w419456) (w810668 : w622630) (w623347 : w709921) (c1 : w715914) (c2 : w068199)
    (w915672 : w202038) (w905775 : w815293) (w383179 : w518447) (d1 : w825791) (d2 : w883844) (d3 : w913223)
    (w485701 : w156162) (e1 : w035431) (e2 : w101302) (f1 : w950006) (f2 : w927513) (w207706 : w028886)
    (g1 : w688820) (g2 : w271748) (w731638 : w365096) (w969539 : w183809)
    (w120277 : w943127) (w393090 : w695869) (w002667 : w434137) : w216952 ∧ w941030 ∧ w068118 :=
  have A : w851393 := ⟨a2, a3, w560602 a3, w531508⟩
  have L : Loc := ⟨A, w747348 A, w583709 A (w747348 A), w462446 A (w747348 A), w810668 A (w747348 A) (w462446 A (w747348 A)), w623347 A (w747348 A)⟩
  have G : w176095 := ⟨L, c1 L, c2 L, w915672 L, w905775 L, w383179 (w747348 A) (c1 L) (c2 L) (w915672 L) (w905775 L), d1, d2, d3, w485701⟩
  ⟨e2 (e1 l a1 G), w002667 (g1 G) (g2 G (f2 L)) (w731638 G) (w969539 G) (w120277 G f1) (w393090 G f1) w485701 (w207706 L)⟩

end w439130.w559789
