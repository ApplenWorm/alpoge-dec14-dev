import P.M72557
import P.M12552
import P.M81242
import P.M77341
import P.M51621

noncomputable section
namespace w439130.V.w121505
open NumberField Module Height w439130.V.v817492 w439130.V.w618655 w439130.V.w052580 w439130.v875870 w667230
open w351061 (w719260)
open Fintype (card)

def w630835 (N : ℕ+) (S : ℕ) : ℕ+ := (N * v038148 (2 ^ S)) ^ S

section
variable {K : Type} [Field K] [CharZero K] {n s : ℕ} (D : Fin n → Derivation ℚ K K)

def w296222 (y : Fin n → K) (l : Fin n) : Derivation ℚ K K := ∑ j, (Matrix.of fun a i => D a (y i))⁻¹ l j • D j

def w834560 (t : Fin s → K) (h : K) : Set K := Set.range t ∪
  {u | ∃ (I : Fin n → Fin s) (L : List (Fin n)), L.length < n ∧ u = w761390 (w296222 D (t ∘ I)) L h}

def w870054 (Φ : Set K) (t : Fin s → K) (b : K) : Prop :=
  ∀ O : ValuationSubring K, w032380 O t → ∃ u : Fin n → K, (∀ i, u i ∈ Φ) ∧ 1 ≤ O.valuation (b * w693344 D u)
end

def Germ.w746658 {F : Type} [Field F] [NumberField F] (𝒢 : Germ F) (Φ : Set 𝒢.K) (N : ℕ+) (w : w877358 F) (ℓ : ℝ) : Prop :=
  ∃ u : Fin 𝒢.s → 𝒢.K, (∀ i, u i ∈ Φ) ∧ w693344 𝒢.D u ≠ 0 ∧
    ℓ ≤ Real.log (w.norm (𝒢.z.val (w693344 𝒢.D u))) - w625083 w (𝒢.z.val ∘ u) + Real.log (w.bound N)

def w637914 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (𝒢 : Germ F) (n a L β : ℕ) (Φ : Finset 𝒢.K), 𝒢.s ≤ n → 𝒢.w131981 a 2 L 3 → 2 ^ (L + w353121 a 2) ≤ β → Φ.card ≤ 2 ^ β →
  (∀ u ∈ Φ, 𝒢.w799124 2 L u) → w536890 (e n β (finrank ℚ F)) (𝒢.z.val ∘ 𝒢.T) ∨ ∀ (N : ℕ+) (ℓ : w877358 F → ℝ),
    ℓ.support.Finite → (∀ w, 𝒢.w746658 Φ N w (ℓ w)) → ∑ᶠ w, ℓ w ≤ (1 / 2 ^ β : ℝ) * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) +
      err n β (finrank ℚ F) (Real.log |(discr F : ℝ)|) + 2 * finrank ℚ F * Real.log (N : ℕ)

def w882758 : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [Finite ι] (𝒢 : Germ F) (a X L : ℕ) (t : ι → 𝒢.K),
  𝒢.w131981 a X L 3 → (∀ l, 𝒢.w799124 X L (t l)) → IntermediateField.adjoin ℚ (Set.range t) = ⊤ →
    ∀ f, v686540 X L 𝒢.T f → 𝒢.w799124 X L f

def w242247 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n g : ℕ) (T : Fin n → K), n ≤ g → AlgebraicIndependent ℚ T →
  {f | w854558 g T f}.Finite ∧ {f | w854558 g T f}.ncard ≤ size (w353121 g 2)

def w413341 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L s : ℕ) (t : Fin s → 𝒢.K) (h : 𝒢.K),
  𝒢.w131981 a X L 4 → s ≤ a → (∀ j, 𝒢.w799124 X L (t j)) → 𝒢.w799124 X L h → (w834560 𝒢.D t h).Finite ∧
    (w834560 𝒢.D t h).ncard ≤ (a + 1) ^ (2 * a + 1) ∧ ∀ u ∈ w834560 𝒢.D t h, 𝒢.w799124 X (L + w353121 a 4) u

def w819699 : Prop := ∀ (F α β : Type) [Field F] [NumberField F] [Fintype α] [Fintype β] (𝒢 : Germ F) (a L : ℕ)
  (y : α → 𝒢.K) (b : β → 𝒢.K), 𝒢.w131981 a 2 L 0 → card α + card β ≤ a → (∀ i, 𝒢.w799124 2 L (y i)) → (∀ j, 𝒢.w799124 2 L (b j)) →
  (∀ O : ValuationSubring 𝒢.K, w032380 O y → ∃ j, 1 ≤ O.valuation (b j)) → ∀ (w : w877358 F) (N : ℕ+),
    (∀ i, w.norm (𝒢.z.val (y i)) ≤ w.bound N) →
      ∃ j, b j ≠ 0 ∧ 1 ≤ w.bound (w630835 N (size (L + w353121 a 4))) * w.norm (𝒢.z.val (b j))

def w622459 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L q s : ℕ) (t : Fin q → Fin s → 𝒢.K),
  𝒢.w131981 a 2 L 1 → q ≤ a → (∀ i j, t i j ≠ 0 ∧ 𝒢.w799124 2 L (t i j)) →
  (∀ O : ValuationSubring 𝒢.K, (∀ c : ℚ, (c : 𝒢.K) ∈ O) → ∃ i, w032380 O (t i)) →
    ∀ w : w877358 F, ∃ i, ∀ j, w.norm (𝒢.z.val (t i j)) ≤ w.bound (w630835 1 (size (L + w353121 a 5)))

def w780227 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L s : ℕ) (t : Fin s → 𝒢.K) (b : 𝒢.K)
  (w : w877358 F) (N : ℕ+), 𝒢.w131981 a 2 L 3 → (∀ j, 𝒢.w799124 2 L (t j)) → 𝒢.w799124 2 L b →
  (∀ j, w.norm (𝒢.z.val (t j)) ≤ w.bound N) → let N' := N ^ (𝒢.s + 1) * w630835 N (size (L + w353121 a 5))
    (∀ Φ : Set 𝒢.K, Φ.Finite → s + Φ.ncard ^ 𝒢.s ≤ a → (∀ u ∈ Φ, 𝒢.w799124 2 L u) → w870054 𝒢.D Φ t b →
      𝒢.w746658 Φ N' w (-Real.log (w.norm (𝒢.z.val b)) - w.w370835)) ∧ (s + s ^ 𝒢.s ≤ a →
    (∀ O : ValuationSubring 𝒢.K, w032380 O t → ∃ I : Fin 𝒢.s → Fin s, 1 ≤ O.valuation (b * v511422 𝒢.D (t ∘ I))) →
      𝒢.w746658 (Set.range t ∪ Set.range fun j => 1 + t j) N' w (-Real.log (w.norm (𝒢.z.val b))))

def w071911 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L q s m : ℕ) (t : Fin q → Fin s → 𝒢.K)
  (f : Fin q → 𝒢.K) (σ : Fin (𝒢.s + 1) → 𝒢.K), 𝒢.w131981 a 2 L 3 → s < a → 0 < m → m ≤ a → (∀ i j, 𝒢.w799124 2 L (t i j)) →
  (∀ i, f i ≠ 0 ∧ 𝒢.w799124 2 L (f i)) → (∀ l, 𝒢.w799124 2 L (σ l)) → σ 0 ≠ 0 →
  (AlgebraicIndependent ℚ fun l : Fin 𝒢.s => σ l.succ / σ 0) →
  (∀ i (O : ValuationSubring 𝒢.K), w032380 O (t i) → ∀ l, σ l * f i ^ m ∈ O) → ∀ (c : w877358 F → Fin q) (N : ℕ+),
    (∀ (w : w877358 F) j, w.norm (𝒢.z.val (t (c w) j)) ≤ w.bound N) → ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      size (L + w353121 a 3) * ((∑ᶠ w : w877358 F, -Real.log (w.norm (𝒢.z.val (f (c w))))) +
        finrank ℚ F * (1 + 2 * Real.log (w630835 N (size (L + w353121 a 5)) : ℕ)))

def w345948 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (F : Type) [Field F] [Algebra k F]
  (P : V.v294081 F), ∃ z : w439130.V.v294081 V.K F, z.val = P.v080867 ∧ (∀ f, f ∈ z.A ↔ w078076 P.pt f) ∧ w214750.v547350 z ∧
    Subfield.closure (z.A : Set V.K) = ⊤

def w686567 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (q s : ℕ) (𝒜 : V.v420879 q s)
  (w107538 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)), (∀ a b, w107538 b (𝒜.τ a) = if a = b then 1 else 0) →
  (∀ O : ValuationSubring V.K, (∀ c : ℚ, (c : V.K) ∈ O) → ∃ i, w032380 O (𝒜.t i)) ∧ ∀ i, (∃ x, x ∈ (𝒜.U i).1) →
    (∀ (K : V.v211053) (φ κ : V.K), K.w943873 (φ • v633096 𝒜.τ) → K.w660656 (𝒜.U i) κ →
      (∀ O : ValuationSubring V.K, w032380 O (𝒜.t i) →
        ∃ I : Fin V.dim → Fin s, 1 ≤ O.valuation (κ / φ * v511422 w107538 (𝒜.t i ∘ I))) ∧
      ∀ (D : V.v211053) (h : V.K), D.w417471 → D.w660656 (𝒜.U i) h →
        w870054 w107538 (w834560 w107538 (𝒜.t i) h) (𝒜.t i) (κ / φ * h)) ∧
    ∀ (A : V.v211053) (m : ℕ) (f σ : V.K), A.w660656 (𝒜.U i) f → A.w884518 m σ →
      ∀ O : ValuationSubring V.K, w032380 O (𝒜.t i) → σ * f ^ m ∈ O

def w456168 (g j : ℕ) : ℕ := 2 ^ w353121 g 5 + (Nat.log 2 (j + 1) + 1)

def w333684 : Prop := ∀ e err, w312125 e err →
  w662566 (fun g j d => e g (w456168 g j) d + w719260 3 (w353121 g 3))
    fun g j d L => err g (w456168 g j) d L + (d * w719260 4 (w353121 g 4) : ℕ)

def w947183 : Prop := w110534 → w311652 → w573378 → v834387 → ∀ e err, w312125 e err → w637914 e err
def w855693 : Prop := w311652 → v834387 → w882758
def w567339 : Prop := w311652 → w573378 → w413341
def w182755 : Prop := w110534 → w311652 → w215011 → w819699
def w245711 : Prop := w110534 → w311652 → w819699 → w622459
def w037203 : Prop := w110534 → w311652 → w573378 → w819699 → w780227
def w474686 : Prop := w110534 → w575420 → w450958 → w426908 w805659.w210951 → w311652 → v834387 →
  w819699 → w071911
def w953514 : Prop := w478902 → w893318 → w179014 → w127531 → w921072 →
  w686567
def w575116 : Prop := w110534 → w945519 → w311652 → w345948 → w686567 → w882758 → w242247 →
  w413341 → w622459 → w780227 → w071911 → (∀ e err, w312125 e err → w637914 e err) →
  w333684
def w378137 : Prop := w110534 → w945519 → w345948 → w686567 → w622459 → w096485 w350872
def w805642 : Prop := w333684 → w168986 → w096485 w350872 → w182471 ∧ w732966
def w295280 : Prop := w311652 → w716025 → w768274 → v834387 → w168986 →
  w214750.w291154 w642877 w642877
def w010373 : Prop := w450958 → w168986 → w214750.w965511 w642877 w642877

end w439130.V.w121505
