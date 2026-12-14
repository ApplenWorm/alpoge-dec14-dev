module
public import P.M59609
public import P.M19983

@[expose] public section

namespace w439130
open v896959

def w882494 (s : ℕ) (w187845 kf : ℕ → ℕ) (d t : ℕ) : ℕ := w500368 d (w807948 d t) s (w900349 s d t) (w187845 (w900349 s d t)) (kf (w900349 s d t))
def w543805 (B w949398 : ℕ → ℕ) (cF : ℕ → ℕ → ℕ) (s : ℕ) (w187845 kf : ℕ → ℕ) (d t : ℕ) : ℕ :=
  w466947 cF d t (B (w949398 (w882494 s w187845 kf d t))) ((B (w949398 (w882494 s w187845 kf d t)) + 1) * w949398 (w882494 s w187845 kf d t))
def w476413 (B w468242 : ℕ → ℕ) (k : ℕ) : ℕ := (B (w468242 k) + B (w468242 k) + 1) * w468242 k
def w806691 (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ A 1 n

def w410218 (B : ℕ → ℕ) : Prop := ∀ T : w673368, T.v855993 → T.w165908 (B T.k) (B T.k)
def w109773 (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → v285448 ι κ φ n s k (B k) (B k)
def w616844 (s : ℕ) (w187845 kf : ℕ → ℕ) : Prop := ∀ l, w117238 s l (w187845 l) (kf l)

theorem v285448.mono {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : v285448 ι κ φ n s k J₀ Q) (w513829 : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : v285448 ι κ φ n s k J₁ Q₁ := by
  intro J z ρ u g τ γ M h1 h2 h3 h4 h5 w911673
  have w373745 : ∀ {f : MvPolynomial ι ℤ}, v665907 k Q₁ J f → v665907 k Q J f := fun hf =>
    ⟨hf.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (w796135 _)).trans (hf.2 a)⟩
  exact h J z ρ u g τ γ M ((Nat.cast_le.2 w513829).trans h1) h2 (fun i => ⟨w373745 (h3 i).1, (h3 i).2⟩)
    (fun j hj => ⟨fun f => ⟨w373745 ((h4 j hj).1 f).1, ((h4 j hj).1 f).2⟩, (h4 j hj).2⟩) h5 w911673

theorem w821162 {B w468242 : ℕ → ℕ} (w734432 : Monotone B) (hM : w410218 B) (hC : w574104 w468242) :
    w109773 (w476413 B w468242) := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 w911673
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 w911673
  exact (h _ _ fun T hT' => (hM T (hT T hT').1).mono (w734432 (hT T hT').2) (w734432 (hT T hT').2)).mono le_rfl
    (Nat.mul_le_mul_right _ (by omega))

theorem w340432 {B w949398 w187845 kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} {s : ℕ} (hB : w109773 B) (hO : w872128 w949398)
    (hF : w797187 cF) (hA : w292731) (hc : w616844 s w187845 kf) (d t : ℕ) :
    w351061.w588642 d (1 / (t + 1)) (w543805 B w949398 cF s w187845 kf d t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact w622566 _ _
  refine v569708 cF hF hA s _ _ d t _ _ hd (hc (w900349 s d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := w875755 s (w900349 s d t) (w187845 (w900349 s d t)) (kf (w900349 s d t)) hd (w619629 d t)
  rw [w882494]
  generalize w500368 d (w807948 d t) s (w900349 s d t) (w187845 (w900349 s d t)) (kf (w900349 s d t)) = k at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have w058584 : k ≤ w949398 k := le_trans (by nlinarith) hs
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
      (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h4.trans w058584) (h3.trans w058584))

theorem w186110 {B w468242 : ℕ → ℕ} (w010438 : Computable B) (w591178 : Computable w468242) : Computable (w476413 B w468242) :=
  w040872 (w947723 (w947723 (w010438.comp w591178) (w010438.comp w591178)) (w004186 1)) w591178

theorem w779665 {B w949398 w187845 kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (s : ℕ) (w010438 : Computable B) (w752463 : Computable w949398)
    (cc : Computable₂ cF) (cm : Computable w187845) (w292559 : Computable kf) : Computable₂ (w543805 B w949398 cF s w187845 kf) := by
  have cl := w586775 s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => w882494 s w187845 kf a.1 a.2 :=
    w061060 s Computable.fst (w806434 Computable.fst Computable.snd) cl (cm.comp cl) (w292559.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => w949398 (w882494 s w187845 kf a.1 a.2) := w752463.comp hk
  have h2 : Computable fun a : ℕ × ℕ => B (w949398 (w882494 s w187845 kf a.1 a.2)) := w010438.comp h1
  exact w246953 cc Computable.fst Computable.snd h2 (w040872 (w947723 h2 (w004186 1)) h1)

theorem w124287 {A : ℕ → ℕ → ℕ} (w929975 : Computable₂ A) : Computable (w806691 A) :=
  v100079 (w004186 3) (w929975.comp (w004186 1) Computable.id)

end w439130
