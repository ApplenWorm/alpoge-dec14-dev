import P.M72022
import P.M77219
set_option autoImplicit false

namespace w740347.S
open MvPolynomial IntermediateField Filter w955610 E291425 ENNReal Matrix
noncomputable section
structure w889322 (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] where
  (s M κ δ : ℕ)
  b : Fin s → Ω
  top : adjoin k (Set.range b) = ⊤
  two : 2 ≤ δ
  pos : 0 < κ
  I : Ideal (w387038 M Ω)
  hom : Hom I
  w281695 : ∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime
  dim : Algebra.trdeg Ω (w387038 M Ω ⧸ I) = (κ + 1 : ℕ)
  F : Fin (M + 1) → w387038 M Ω
  w169362 : ∀ j, (F j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  w455305 : ∀ (L : Type) [Field L] [Algebra Ω L] (O : ValuationSubring L) (x : Fin (M + 1) → L), (∀ c : k, algebraMap Ω L (algebraMap k Ω c) ∈ O) →
    (∀ i, algebraMap Ω L (b i) ∈ O) → I ≤ w001567 Ω x → w874281 O (v987712 F x) = w874281 O x ^ δ
def w884680 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : w889322 ℚ Ω), ∃ (A : v393366 Φ.I) (l c : ℕ) (b : Fin l → Ω) (w : Fin 2 → ℕ),
  ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L]
    [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), w963519 ℚ D y → v658437 Φ.I Φ.κ x →
    (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      w799124 D (η * (C.map (algebraMap Ω L) *ᵥ w401430 (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (w874281 O (algebraMap Ω L ∘ b)) ^ (c * Φ.δ ^ ν) * ∏ i, w874281 O ((v987712 Φ.F)^[ν] (x i)) ^ w a

structure v930451 (d : ℕ) (σ : w816080) extends w740347.v930451 σ where
  K : σ.I → v896959
  deg : ∀ i, Module.finrank ℚ (K i).F ≤ d
  ω : σ.I → ℝ
  nn : ∀ i, 0 ≤ ω i
variable {σ : w816080} {d : ℕ}
def w816339 (K : σ.I → v896959) (a : σ.Q) : Prop := ∀ᶠ i in σ.U, σ.rep a i ∈ (K i).F
def v930451.w719490 (D : v930451 d σ) (c : ℕ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ w001567 σ.Q x ∧ (∀ j, w816339 D.K (x j)) ∧
  ∀ᶠ i in σ.U, ∃ C : ℝ, ∀ n, v818239 ((v987712 (D.f i))^[n] fun j => σ.rep (x j) i) ≤ c * D.ω i * D.δ ^ n + C}
def v930451.P (D : v930451 d σ) : Set (Fin (D.M + 1) → σ.Q) := ⋃ c, D.w719490 c
structure w704127 (d : ℕ) (σ : w816080) extends toS : v930451 d σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (w387038 M σ.Q ⧸ I) = (κ + 1 : ℕ)
  w006465 : ∀ x ∈ toS.P, ∃ c : σ.Q, c • v987712 F x ∈ toS.P
  dense : ∀ (G : w387038 M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ toS.w719490 1, eval x G ≠ 0
def w704127.w254213 (D : w704127 d σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  w001567 σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ w874281 O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
structure w161820 (d : ℕ) (σ : w816080) extends w704127 d σ where
  w619158 : tow704127.w254213
  frame : 1 ∈ toS.P ∧ ∀ j, Pi.single j 1 ∈ toS.P
  s : ℕ
  y : Fin s → Fin (M + 1) → σ.Q
  mem : ∀ i, y i ∈ toS.P ∧ y i 0 = 1
  small : σ.v054060 ω = 0
  one : σ.w868153 y.uncurry = 1
  w309973 : w673381 (adjoin ℚ (Set.range y.uncurry)) I F
abbrev w161820.E (D : w161820 d σ) : IntermediateField ℚ σ.Q := adjoin ℚ (Set.range D.y.uncurry)
abbrev w161820.J (D : w161820 d σ) : Ideal (w387038 D.M D.E) := D.I.comap (MvPolynomial.map (algebraMap D.E σ.Q))
def w704127.w841544 (D : w704127 d σ) : Prop := Tendsto D.ω σ.U (nhds 0)
def w883958 : Prop := ¬ v721114 → ∃ σ, ∃ D : w704127 1 σ, D.w841544
def w876214 : Prop := ∀ σ (D : w704127 1 σ), D.w841544 → ∃ D : w704127 1 σ, D.w841544 ∧ D.w254213
def w846000 : Prop := ∀ σ (D : w704127 1 σ), D.w841544 → D.w254213 → ∃ σ', Nonempty (w161820 1 σ')
def w097535 : Prop := ¬ w805659 → ∃ d σ, Nonempty (w161820 d σ)
def w181154 : Prop := v721114 → w551207
def w231710 : Prop := ∀ d σ (D : w161820 d σ), ∃ C ≠ ⊤, ∀ x ∈ D.toS.P, σ.w868153 x ≤ C
def w760416 (d : ℕ) : Prop := ∃ c : ℕ, ∀ (σ : w816080) (K : σ.I → v896959) (T : Set σ.Q) (H : ℝ≥0∞), (∀ i, Module.finrank ℚ (K i).F ≤ d) → H ≠ ⊤ →
  (∀ a ∈ T, w816339 K a ∧ σ.w868153 ![1, a] ≤ H) → ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (e : L →+* σ.Q) n
  (D : Fin n → Derivation ℚ L L) y (U : Finset (Fin n → L)), w963519 ℚ D y → (∀ i, e (y i) ∈ adjoin ℚ T) →
  (∀ u ∈ U, w527511 D u ≠ 0 ∧ ∀ i, e (u i) ∈ adjoin ℚ T) → σ.w130151 (fun u : U => e (w527511 D u.1)) (fun u i => e (u.1 i)) (c * H)
def w645496 (d : ℕ) : Prop := ∀ σ (D : w161820 d σ), ∃ (A : v393366 D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.toS.P) → v658437 D.J D.κ x → σ.w868153 (C *ᵥ w401430 (A.P a) x) ≤ C₀
def w954241 (d : ℕ) : Prop := ∀ σ (D : w161820 d σ), ∃ (A : v393366 D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : w387038 D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.toS.P ∧
    ∀ a, ∀ z ∈ ({x, v987712 D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.w868153 (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def w773204 : Prop := w231710 → (w760416 1 → w740347.w884680 → w645496 1) ∧ ∀ d, w760416 d → w884680 → w645496 d
def w133676 : Prop := ∀ d, w645496 d → w954241 d
def w793860 : Prop := w231710 → ∀ d, w954241 d → ∀ σ, IsEmpty (w161820 d σ)

theorem w069828 (red : w883958) (w225675 : w876214) (w676138 : w846000) (hb : w231710) (w600593 : w760416 1) (w301740 : w740347.w884680) (w042049 : w773204) (cr : w133676) (en : w793860) : v721114 :=
  by_contra fun h => by
    obtain ⟨σ, D, t⟩ := red h
    obtain ⟨D, t, c⟩ := w225675 σ D t
    obtain ⟨σ, ⟨G⟩⟩ := w676138 σ D t c
    exact (en hb 1 (cr 1 ((w042049 hb).1 w600593 w301740)) σ).false G
theorem w371936 (red : w097535) (hb : w231710) (w600593 : ∀ d, w760416 d) (w301740 : w884680) (w042049 : w773204) (cr : w133676) (en : w793860) : w805659 := by_contra fun h => by
  obtain ⟨d, σ, ⟨G⟩⟩ := red h
  exact (en hb d (cr d ((w042049 hb).2 d (w600593 d) w301740)) σ).false G

end
end w740347.S
