import P.M16209
import P.M21747

noncomputable section

namespace w439130.w902588.v581810

open Module
open scoped NNReal Classical

set_option linter.unusedVariables false

def w186646 : Prop := w843312 fun k F _ _ _ _ X => ∀ (P : w877358 k F) (z : F), P.v121985 z = 1 →
  (∀ i f g, P.v010477 z i (f + g) = P.v010477 z i f + P.v010477 z i g) ∧
  (∀ i (c : k) f, P.v010477 z i (c • f) = c * P.v010477 z i f) ∧
  (∀ (i j : ℤ) f, P.v010477 z i (z ^ j * f) = P.v010477 z (i - j) f) ∧
  (∀ i c, P.v010477 z i (algebraMap k F c) = if i = 0 then c else 0) ∧
  (∀ i f, P.v494659 i f ↔ ∀ l < i, P.v010477 z l f = 0) ∧
  (∀ i f, P.v010477 z i (X.D f / X.D z) = ((i + 1 : ℤ) : k) * P.v010477 z (i + 1) f) ∧
  (∀ f, P.v494659 0 f → P.val f = P.v010477 z 0 f) ∧
  (∀ i j f g, P.v494659 i f → P.v494659 j g → P.v010477 z (i + j) (f * g) = P.v010477 z i f * P.v010477 z j g) ∧
  (∀ (n i : ℤ) q, P.v494659 (i - n * X.K P) q ↔ P.v494659 i (q / X.D z ^ n)) ∧
  ∀ f, X.v163401 P f = P.v010477 z (-1) (f / X.D z)

def w348560 : Prop := w843312 fun k F _ _ _ _ X =>
  (∀ (d : Derivation ℤ k k) (f : F), ∃! a : Derivation ℤ F F, w076961 d a ∧ a X.x = f) ∧
  (∀ f, w076961 (0 : Derivation ℤ k k) (v048733 X f) ∧ ∀ h, v048733 X f h = f * X.D h) ∧
  (∀ n f g q, v056009 X n (v048733 X f) (v056009 X n (v048733 X g) q) - v056009 X n (v048733 X g) (v056009 X n (v048733 X f) q) =
    v056009 X n (v048733 X (f * X.D g - g * X.D f)) q) ∧
  ∀ (d : Derivation ℤ k k) a, w076961 d a → (∀ a', w076961 d a' → a' = a + v048733 X (a' X.x - a X.x)) ∧
    ∀ (n : ℤ) z q, X.D z ≠ 0 →
      v056009 X n a q / X.D z ^ n = a (q / X.D z ^ n) + n * (X.D (a z) / X.D z) * (q / X.D z ^ n)

def w089938 : Prop := w843312 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F), w076961 d a →
  (∃ D N, w071360 a D (fun P : w877358 k F => P.v901826) N) ∧ ∀ (P : w877358 k F) z, P.v121985 z = 1 →
    (∀ N : ℕ, P.v494659 (1 - N) (a z) → ∀ i h, P.v494659 i h → P.v494659 (i - N) (a h) ∧ ∀ n, P.v494659 (i - N) (v056009 X n a h)) ∧
    (P.v494659 0 (a z) → ∀ h, (P.v494659 0 h → P.v494659 0 (a h)) ∧
      ∀ n, P.v494659 (-(n * X.K P)) h → P.v494659 (-(n * X.K P)) (v056009 X n a h)) ∧
    (∀ z', P.v121985 z' = 1 → P.v494659 (X.K P) (a z' / X.D z' - a z / X.D z)) ∧
    ∀ n j l : ℤ, v325187 X n z P j (v056009 X n a (z ^ l * X.D z ^ n)) =
      P.v010477 z (j - l + 1) (a z) * ((l + n * (j - l + 1) : ℤ) : k)

def w695457 : Prop := w843312 fun k F _ _ _ _ X => ∀ (n : ℤ) (z : w877358 k F → F),
  (∀ P : w877358 k F, P.v121985 (z P) = 1) → ∃ Y : w911996 k F (w877358 k F), (∀ P i q, Y.c P i q = v325187 X n (z P) P i q) ∧
    (∀ P i q, Y.G P i q ↔ P.v494659 (i - n * X.K P) q) ∧
    (∀ (Q : w877358 k F) (v : w877358 k F × ℕ →₀ k), ∃ q, ∀ y : w877358 k F × ℕ, y.1 ≠ Q → Y.w455305 q y = v y) ∧
    ∀ f, ∃ T : End k F, (∀ q, T q = v056009 X n (v048733 X f) q) ∧ Y.v719381 n T fun P i => P.v010477 (z P) i (f * X.D (z P))

def w457848 : Prop := w843312 fun k F _ _ _ _ X => ∀ f (D : Finset (w877358 k F)) z N, D.Nonempty →
  w071360 (v048733 X f) D z N → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ, w041631 k q (X.R n 0) →
    v753664 X n (v048733 X f) D z N q τ → τ = (w108676 n : k) * σ

def w670505 : Prop := w843312 fun k F _ _ _ _ X => ∀ n : ℤ,
  (2 ≤ w236986 k F → 2 ≤ n → ∀ (P : w877358 k F) z, P.v121985 z = 1 → ∃ e, v383891 X n P z e) ∧
  ∀ (d : Derivation ℤ k k) a (D : Finset (w877358 k F)) z N (e : w877358 k F → ℕ → F) (r : ℕ) (q : Fin r → F),
    w076961 d a → w071360 a D z N → (∀ P ∈ D, v383891 X n P (z P) (e P)) → Submodule.span k (Set.range q) = X.R n 0 →
      ∃ τ, w638679 X n a D z N e q τ

def w730952 : Prop := w843312 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D D' : Finset (w877358 k F)) z z'
  (N N' : ℕ), w076961 d a → w071360 a D z N → D ⊆ D' → N < N' → (∀ P ∈ D, z' P = z P) → (∀ P ∈ D', P.v121985 (z' P) = 1) →
    w071360 a D' z' N' ∧ ∀ n (e e' : w877358 k F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ P ∈ D, e' P = e P) →
      (∀ P ∈ D', v383891 X n P (z' P) (e' P)) → (∀ i, q i ∈ X.R n 0) → w638679 X n a D z N e q τ →
        w638679 X n a D' z' N' e' q τ

def v687229 : Prop := w843312 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) (u : k) a a'
  (D D' : Finset (w877358 k F)) z z' N N', w076961 d a → w076961 (u • d) a' → w071360 a D z N → w071360 a' D' z' N' →
    Disjoint D D' → D'.Nonempty → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ τ', w041631 k q (X.R n 0) →
      v753664 X n a D z N q τ → v753664 X n a' D' z' N' q τ' → τ' = u * τ + (w108676 n : k) * σ

def w196431 : Prop := w843312 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D : Finset (w877358 k F)) z N n
  (r : ℕ) (q : Fin r → F) (g : Matrix (Fin r) (Fin r) k) τ, w076961 d a → (∀ P ∈ D, P.v121985 (z P) = 1) →
    (∀ i, q i ∈ X.R n 0) → g.det ≠ 0 → v753664 X n a D z N q τ →
      v753664 X n a D z N (fun i => ∑ j, g i j • q j) (τ + d g.det / g.det)

def w325313 : Prop := w843312 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D : Finset (w877358 k F)) z N,
  w076961 d a → w071360 a D z N → ∀ q ∈ X.R 2 0, w076561 X a q = ∑ P ∈ D, P.v010477 (z P) (-1) (q / X.D (z P) ^ 2 * a (z P))

def w829353 : Prop := w843312 fun k F _ _ _ _ X =>
  ∃ θ : Derivation ℤ k k →ₗ[k] X.R 2 0 →ₗ[k] k, ∀ d a, w076961 d a → ∀ q : X.R 2 0, w076561 X a q = θ d q

def w023409 : Prop := w843312 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (y : w877358 k F) (c : k),
  w076961 d a → (∀ q ∈ X.R 2 0, w076561 X a q = c * v325187 X 2 y.v901826 y 0 q) → ∃ a', w076961 d a' ∧
    y.v494659 0 (a' y.v901826 - c • y.v901826⁻¹) ∧ ∀ P : w877358 k F, P ≠ y → P.v494659 0 (a' P.v901826)

def w664247 : Prop := w843312 fun k F _ _ _ _ X => ∀ (j : w205338 k F F) (d d' : Derivation ℤ k k) a,
  (∀ c, d' (j.τ c) = j.τ (d c)) → w076961 d a → ∃ a', w076961 d' a' ∧ ∀ q ∈ X.R 2 0,
    j.σ q * X.D (j.σ X.x) ^ 2 ∈ X.R 2 0 → w076561 X a' (j.σ q * X.D (j.σ X.x) ^ 2) = j.τ (w076561 X a q)

def w092274 : Prop := ∀ (L : Type) [Field L] (S : w753444 L) (n : ℤ) (z : ∀ β : S.w931005, S.K β.1),
  (∀ β : S.w931005, β.2.v121985 (z β) = 1) → ∃ Y : w911996 L (∀ i, S.K i) S.w931005, (∀ β i q, Y.c β i q = w366237 S n z β i q) ∧
    (∀ β i q, Y.G β i q ↔ β.2.v494659 (i - n * (S.X β.1).K β.2) (q β.1)) ∧
    (∀ (Q : ∀ i, w877358 L (S.K i)) (v : S.w931005 × ℕ →₀ L), ∃ q, ∀ y : S.w931005 × ℕ, y.1.2 ≠ Q y.1.1 → Y.w455305 q y = v y) ∧
    ∀ f, ∃ T : End L (∀ i, S.K i), (∀ q, T q = w713079 S n f q) ∧
      Y.v719381 n T fun β i => β.2.v010477 (z β) i (f β.1 * (S.X β.1).D (z β))

def w082038 : Prop := ∀ (L ι : Type) [Field L] (S : w753444 L) (n : ℤ) z (Y : w911996 L (∀ i, S.K i) S.w931005) (π : ι → S.w931005)
  (D : Finset ι) (e : ι → ℕ → ∀ i, S.K i) (r : ℕ) (q : Fin r → ∀ i, S.K i), 1 ≤ n →
  (∀ β i f, Y.c β i f = w366237 S n z β i f) → (∀ β i f, Y.G β i f ↔ β.2.v494659 (i - n * (S.X β.1).K β.2) (f β.1)) →
  (∀ (Q : ∀ i, w877358 L (S.K i)) (v : S.w931005 × ℕ →₀ L), ∃ f, ∀ y : S.w931005 × ℕ, y.1.2 ≠ Q y.1.1 → Y.w455305 f y = v y) →
  w539031 S π D → (∀ x ∈ D, w682837 S n (π x) z (e x)) → w041631 L q (S.w380327 n 0) → ∃ Γ, Y.w198344 n S.v259673 Γ π D e q

def w820953 : Prop := ∀ (L ι : Type) [Field L] (S : w753444 L) f (π : ι → S.w931005) (D : Finset ι) z N, w539031 S π D →
  w039066 S f π D z N → ∃ σ : L, ∀ n ≥ (1 : ℤ), ∀ (e : ι → ℕ → ∀ i, S.K i) (r : ℕ) (q : Fin r → ∀ i, S.K i) τ,
    w041631 L q (S.w380327 n 0) → (∀ x ∈ D, w682837 S n (π x) z (e x)) → w496460 S n f π D z N e q τ →
      2 * τ = (w108676 n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.v259673, w919816 S f z β

def w174967 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ c, b c ≤ 1 ↔ ∃ l : L, w623087 b c l) ∧ (∀ c (l l' : L), w623087 b c l → w623087 b c l' → l = l') ∧
  (∀ c c' (l l' : L), w623087 b c l → w623087 b c' l' → w623087 b (c + c') (l + l') ∧ w623087 b (c * c') (l * l')) ∧
  (∀ i c (l : L) f, w623087 b c l → M.v i f ≤ 1 → M.v i (c • f) ≤ 1 ∧ M.red i (c • f) = l • M.red i f) ∧
  (∀ i f g (n : ℤ), M.v i f ≤ 1 → M.v i g = 1 → M.red i (f * g ^ n) = M.red i f * M.red i g ^ n) ∧
  (∀ i (κ : Type) (s : Finset κ) (f : κ → F), (∀ x ∈ s, M.v i (f x) ≤ 1) →
    M.v i (∑ x ∈ s, f x) ≤ 1 ∧ M.red i (∑ x ∈ s, f x) = ∑ x ∈ s, M.red i (f x)) ∧
  (∀ (β : S.w931005) (n : ℤ) q, M.v β.1 (q / X.D (M.par β) ^ n) = M.w393737 X n β.1 q ∧ (M.w393737 X n β.1 q ≤ 1 →
    M.red β.1 (q / X.D (M.par β) ^ n) = M.w785338 X n q β.1 / (S.X β.1).D (w840902 M β) ^ n)) ∧
  (∀ E E', M.push (E + E') = M.push E + M.push E') ∧
  (∀ x j, M.push (Finsupp.single x j) = Pi.single (M.sp x).1 (Finsupp.single (M.sp x).2 j)) ∧
  ∀ D₀ : Finset (w877358 Ω F), ∃ D, w539031 S M.sp D ∧ Disjoint D₀ D

def w028753 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => ∀ x, M.sp x ∉ S.v259673 →
  x.v121985 (w481399 M x) = 1 ∧ X.D (w481399 M x) = X.D (M.par (M.sp x)) ∧ M.v (M.sp x).1 (w481399 M x) = 1 ∧
  M.red (M.sp x).1 (w481399 M x) = w840902 M (M.sp x) ∧
  (∀ h, M.v (M.sp x).1 h ≤ 1 → (∀ y ≠ x, M.sp y = M.sp x → y.v494659 0 h) →
    ∀ i, w623087 b (x.v010477 (w481399 M x) i h) ((M.sp x).2.v010477 (w840902 M (M.sp x)) i (M.red (M.sp x).1 h))) ∧
  ∀ (n : ℤ) q, M.w393737 X n (M.sp x).1 q ≤ 1 → (∀ y ≠ x, M.sp y = M.sp x → y.v494659 (-(n * X.K y)) q) →
    ∀ i, w623087 b (v325187 X n (w481399 M x) x i q) (w366237 S n (w840902 M) (M.sp x) i (M.w785338 X n q))

def w925509 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (d : Derivation ℤ Ω Ω) a i, w980634 b d →
  Flat L b d → w076961 d a → M.v i (a (M.z i)) ≤ 1 →
    (∀ h, M.v i h ≤ 1 → M.red i (a h) = w947302 M a i * (S.X i).D (M.red i h)) ∧
    ∀ n q, M.w393737 X n i q ≤ 1 → M.w393737 X n i (v056009 X n a q) ≤ 1 ∧
      M.w785338 X n (v056009 X n a q) i = w713079 S n (w947302 M a) (M.w785338 X n q) i

def w985426 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a D N, Integral M b d a D N → Flat L b d →
  w039066 S (w947302 M a) M.sp D (w840902 M) N ∧
  (∀ x ∈ D, w623087 b (x.v010477 (w481399 M x) 1 (a (w481399 M x))) (w919816 S (w947302 M a) (w840902 M) (M.sp x))) ∧
  ∀ β ∈ S.v259673, ∀ c, w800083 M β c →
    w623087 b (d c / c) (w919816 S (w947302 M a) (w840902 M) β + w919816 S (w947302 M a) (w840902 M) (S.w224517 β))

def w760012 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (W : Submodule Ω F) (h s : S.ι → F),
  Module.Finite Ω W → ∃ w₀ ∈ W, ∀ w ∈ W,
    (Finset.univ.sup fun i => M.v i (h i - w₀ * s i)) ≤ Finset.univ.sup fun i => M.v i (h i - w * s i)

def w883491 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => ∀ D, w539031 S M.sp D → ∃ N₀ : ℕ, ∀ N ≥ N₀,
  ∀ f, w039066 S f M.sp D (w840902 M) N → (∀ β ∈ S.v259673, w919816 S f (w840902 M) β + w919816 S f (w840902 M) (S.w224517 β) = 0) →
    ∃ w, w071360 (v048733 X w) D (w481399 M) N ∧ (∀ i, M.v i (v048733 X w (M.z i)) ≤ 1) ∧ w947302 M (v048733 X w) = f

def w621266 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => ∀ d D, w980634 b d → w539031 S M.sp D →
  ∃ a N, Integral M b d a D N

def w572524 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => S.w252693 → ∀ n ≥ (2 : ℤ), ∀ x, M.sp x ∉ S.v259673 →
  ∃ e, v383891 X n x (w481399 M x) e ∧ (∀ j i, M.w393737 X n i (e j) ≤ 1) ∧
    w682837 S n (M.sp x) (w840902 M) fun j => M.w785338 X n (e j)

def w761878 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => S.w252693 → ∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (q : Fin r → F),
  Submodule.span Ω (Set.range q) = X.R n 0 → w430315 b (w460837 X n b) q → w041631 L (fun j => M.w785338 X n (q j)) (S.w380327 n 0)

def w200909 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a D N, Integral M b d a D N → Flat L b d →
  ∀ n ≥ (1 : ℤ), ∀ (e : w877358 Ω F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ j, q j ∈ X.R n 0) →
    w430315 b (w460837 X n b) q → (∀ x ∈ D, v383891 X n x (w481399 M x) (e x) ∧ ∀ j i, M.w393737 X n i (e x j) ≤ 1) →
    w638679 X n a D (w481399 M) N e q τ → ∃ l, w623087 b τ l ∧
      w496460 S n (w947302 M a) M.sp D (w840902 M) N (fun x j => M.w785338 X n (e x j)) (fun j => M.w785338 X n (q j)) l

def w216578 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => S.w252693 → ∀ d (D₀ : Finset (w877358 Ω F))
  (ρ : S.w931005 → L), w980634 b d → Flat L b d → (∀ β ∈ S.v259673, ∃ c, w800083 M β c ∧ w623087 b (d c / c) (ρ β)) →
    ∃ (a : Derivation ℤ F F) (D : Finset (w877358 Ω F)) (N : ℕ) (σ : L), w076961 d a ∧ D.Nonempty ∧ Disjoint D₀ D ∧
      w071360 a D (w481399 M) N ∧ ∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (q : Fin r → F), Submodule.span Ω (Set.range q) = X.R n 0 →
        w430315 b (w460837 X n b) q → ∃ τ, v753664 X n a D (w481399 M) N q τ ∧
          w623087 b (4 * τ) ((w108676 n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.v259673, ρ β)

def w454563 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a, w980634 b d → w076961 d a → ∀ q ∈ X.R 2 0,
  b (w076561 X a q) ≤ w460837 X 2 b q ∧ (Flat L b d → S.v259673 = ∅ → w460837 X 2 b q ≤ 1 → b (w076561 X a q) < 1)

def w729786 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ b, C.w767388 b → ∃ (r : ℕ) (q : Fin r → F),
  Submodule.span Ω (Set.range q) = C.X.R 2 0 ∧ w430315 b.1 (C.ν 2 b) q ∧ ∀ γ i, C.ρ γ (q i) = q i

def w159485 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (τ : Ω) (φ : w267866 L t → ℚ), (∀ b, w673117 b τ (φ b)) →
    (∀ (b : w267866 L t) ρ, w673117 b τ ρ → ρ = φ b) ∧ v114827 (fun b => (φ b : ℝ)) ∧ v463997 (fun b => (φ b : ℝ)) = 0

def w788159 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∃ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap L Ω c) = 0) ∧ ∀ b : w267866 L t, ∃ u : Ω, w980634 b.1 (u • d) ∧
    (∀ c, c ≠ 0 → ∃ ρ : ℚ, w553964 (b.1 c) = ρ ∧ b.1 (u * d c / c - ρ) < 1) ∧
    ∀ τ (ρ : ℚ), b.1 (u * τ - ρ) < 1 → w673117 b τ ρ

def w507421 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ n ≥ (2 : ℤ), ∀ (r r' : ℕ) (e : Fin r → F)
  (e' : Fin r' → F), w041631 Ω e (C.X.R n 0) → w041631 Ω e' (C.X.R 2 0) → ∃ τ : Ω, ∀ (b : w267866 L t) (S : w753444 L)
    (M : w289150 Ω F S), w887255 C.X b.1 M → S.w252693 → ∃ ρ : ℚ, w673117 b τ ρ ∧
      (ρ : ℝ) = 13 * w553964 (w907786 Ω (C.ν n b) e) - w108676 n * w553964 (w907786 Ω (C.ν 2 b) e') +
        (13 * (n * (n - 1) / 2 : ℝ) - w108676 n) * M.v333875

def w889545 : Prop := w325526 → w186646
def w627905 : Prop := w325526 → w348560
def w138038 : Prop := w325526 → w186646 → w348560 → w089938
def w341198 : Prop := w325526 → w186646 → w348560 → w089938 → w695457
def w618040 : Prop := w325526 → w186646 → w348560 → w768047 → w695457 → w457848
def w709513 : Prop := w325526 → w186646 → w089938 → w670505
def w498333 : Prop := w325526 → w186646 → w089938 → w730952
def w748449 : Prop := w325526 → w186646 → w348560 → w730952 → w457848 → v687229
def w269567 : Prop := w325526 → w186646 → w725713 → w196431
def w437974 : Prop := w325526 → w186646 → w089938 → w325313
def w855594 : Prop := w325526 → w186646 → w348560 → w089938 → w325313 → w829353
def w201799 : Prop := w325526 → w186646 → w348560 → w089938 → w325313 → w023409
def w350594 : Prop := w325526 → w186646 → w089938 → w325313 → w664247
def w373847 : Prop := w325526 → w186646 → w348560 → w325313 → w829353 → w023409 → w664247 → v436139
def w894844 : Prop := w695457 → w092274
def w770033 : Prop := w325526 → w792033 → w082038
def w968138 : Prop := w325526 → w186646 → w348560 → w768047 → w092274 → w082038 → w820953
def w235835 : Prop := w325526 → w900823 → w792033 → w738162 → w174967
def w611624 : Prop := w325526 → w792033 → w738162 → w186646 → w174967 → w028753
def w789479 : Prop := w325526 → w792033 → w738162 → w348560 → w174967 → w925509
def w079343 : Prop := w325526 → w792033 → w186646 → w089938 → w174967 → w028753 → w925509 → w985426
def w033186 : Prop := w900823 → w760012
def w204745 : Prop := w325526 → w792033 → w738162 → w527604 → w186646 → w348560 → w089938 → w174967 →
  w028753 → w883491
def w828073 : Prop := w325526 → w186646 → w348560 → w089938 → w174967 → w028753 → w985426 → w760012 → w883491 →
  w621266
def w248245 : Prop := w325526 → w792033 → w738162 → w527604 → w186646 → w174967 → w028753 → w572524
def w398987 : Prop := w792033 → w738162 → w174967 → w761878
def w960445 : Prop := w325526 → w738162 → w186646 → w089938 → w174967 → w028753 → w925509 → w985426 → w200909
def w549980 : Prop := w670505 → w820953 → w174967 → w985426 → w621266 → w572524 → w761878 → w200909 →
  w216578
def w377969 : Prop := w325526 → w792033 → w738162 → w186646 → w089938 → w325313 → w829353 → w174967 → w028753 →
  w925509 → w985426 → w621266 → w454563
def w367737 : Prop := w325526 → w900823 → w792033 → w738162 → w277282 → w729786
def w610019 : Prop := w325526 → w900823 → w961780
def w897268 : Prop := w900823 → w290191 → v436139 → w961780 → w454563 → w729786 → w723051
def w786966 : Prop := w325526 → w900823 → w159485
def w339405 : Prop := w325526 → w961780 → w788159
def w265860 : Prop := w325526 → w900823 → w792033 → w277282 → w348560 → w089938 → w670505 → v687229 →
  w196431 → w216578 → w788159 → w507421
def w879300 : Prop := w900823 → w014104 → w277282 → w159485 → w507421 → w975497

end w439130.w902588.v581810
