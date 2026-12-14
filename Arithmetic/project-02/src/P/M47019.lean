module
public import P.M87404
public import P.M78901
public import P.M88644

@[expose] public section

noncomputable section
namespace w439130.w777336
open MvPolynomial NumberField Module w439130.V w439130.V.w618655 w439130.V.w052580 w439130.V.w052580.w552718 w351061
open w439130.w534333 w439130.w534333.w634635

namespace w464641

theorem w354289 {τ K : Type} [CommRing K] (y : τ → K) : w854558 2 y (1 : K) := by
  obtain ⟨-, -, hX, hC, -, w081924, -⟩ := w951798 (Option τ) τ 1 1 (X none) (C (-1))
  refine ⟨X none + C (-1), fun h => ?_, w081924 (hX none) (hC (-1) (by norm_num)), by simp⟩
  have := congrArg (eval fun _ => (0 : ℤ)) h
  simp at this

open Classical in
def w662598 {ι K : Type} [Fintype ι] [Zero K] (w : ι → K) (i : ι) :
    MvPolynomial (Fin (Nat.card (w704610 w) + 1)) ℤ :=
  if h : w i = 0 then 0 else X (w835044 w i h)

theorem w838831 {ι K : Type} [Fintype ι] [Field K] (w : ι → K) (i : ι) :
    aeval (v812463 w w) (w662598 w i) = w i := by
  unfold w662598
  split_ifs with h
  · rw [map_zero, h]
  · rw [aeval_X, w720682]

theorem w778010 {ι K : Type} [Fintype ι] [Field K] (w : ι → K) {g : ℕ}
    {p : MvPolynomial ι ℤ} (hp : v992012 g p) :
    v992012 (2 * g) (aeval (w662598 w) p) ∧ aeval (v812463 w w) (aeval (w662598 w) p) = aeval w p := by
  obtain ⟨-, h0, hX, -, -, -, -, -, -, -, -, w000881, -⟩ :=
    w951798 ι (Fin (Nat.card (w704610 w) + 1)) g 1 p 0
  obtain ⟨-, w918091, hX', -⟩ := w951798 (Fin (Nat.card (w704610 w) + 1)) ι 1 1 0 0
  refine ⟨?_, ?_⟩
  · have hb := w000881 hp (w662598 w) fun i => by
      unfold w662598
      split_ifs
      · exact w918091
      · exact hX' _
    rwa [mul_one, ← two_mul] at hb
  · rw [aeval_eq_bind₁, aeval_bind₁]
    exact congrArg (fun v => aeval v p) (funext (w838831 w))

theorem w301640 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]
    (w960514 : w892421) (w634891 : v875870.w604267.w090592) {A : ℕ → ℕ} {e : ℕ → ℕ → ℕ}
    {err : ℕ → ℕ → ℝ → ℝ} (w493937 : w056610.w375652 (fun _ P m f => ∀ i, w287141 P m 0 (f i)) A e err)
    {ι : Type} [Fintype ι] (w : ι → K) (hgen : gen w = ⊤) {n m g : ℕ} (T : Fin n → ι)
    (ht : AlgebraicIndependent ℚ fun l => w (T l)) (hw : ∀ o, w854558 g (fun l => w (T l)) (w o))
    (f : Fin (n + 1) → K) (hf : ∀ i, w913216 g w (f i)) (w619423 : w736076 k m (fun l => w (T l)) f)
    (w802162 : IsTranscendenceBasis ℚ fun l => w (T l)) (w107538 : Basis (Fin n) K (Derivation ℚ K K))
    (hι : Fintype.card ι ≤ g + 2) (hmn : m + n ≤ g + 1) (F : Type) [Field F] [NumberField F] (w' : ι → F)
    (hspec : w440010 w w') :
    w536890 (e ((g + 2) ^ 2) (finrank ℚ F)) (fun l => w' (T l)) ∨
      Height.logHeight (v812463 w w') / finrank ℚ F ≤
        err ((g + 2) ^ 2) (finrank ℚ F) (Real.log |(discr F : ℝ)|) := by
  set t : Fin n → K := fun l => w (T l)
  have w268762 : w294856 w107538 t ≠ 0 := w859700 w107538 t w802162
  set P := w258928 w hgen w107538
  set f' : Fin (P.n + 1) → P.K := fun i => f i * w294856 w107538 t ^ m
  set s := (g + 2) ^ 2 with hs
  have hg3 : g + 3 ≤ s := by rw [hs]; nlinarith
  have w818222 : 2 * g + m * n ≤ s := by
    have h1 : m * n ≤ (g + 1) * (g + 1) := (Nat.mul_le_mul (by omega) (by omega) : m * n ≤ _)
    rw [hs]; nlinarith
  have w551916 : P.M ≤ Fintype.card ι := w318111 w hgen w107538
  have hPx : ∀ l, w854558 s t (P.x l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · rw [P.x_zero]
      exact w968506 (w354289 t) (by omega)
    · exact w968506 (hw _) (by omega)
  have htne : ∀ l, w (T l) ≠ 0 := fun l => ht.ne_zero l
  obtain ⟨T', w918644, w523575⟩ : ∃ T' : Fin n → Fin (P.M + 1), (∀ l, v812463 w w (T' l) = t l) ∧
      ∀ (F : Type) [One F] (w' : ι → F) (l : Fin n), v812463 w w' (T' l) = w' (T l) :=
    ⟨fun l => w835044 w (T l) (htne l), fun l => w720682 w w _ (htne l),
      fun _ _ w' l => w720682 w w' _ (htne l)⟩
  have w790002 : (P.x ∘ T' : Fin P.n → P.K) = t := funext w918644
  have w365541 : ∀ i, f' i / P.w965591 (P.x ∘ T') ^ m = f i * (∏ l, t l) ^ m := by
    intro i
    rw [w561755, show w294856 P.w107538 (P.x ∘ T') = w294856 w107538 t from
      congrArg (w294856 w107538) w790002]
    change f i * w294856 w107538 t ^ m / (w294856 w107538 t / ∏ l, v812463 w w (T' l)) ^ m = _
    simp only [w918644]
    exact w395922 w268762
  have w714213 : ∀ i, w913216 s P.x (f' i / P.w965591 (P.x ∘ T') ^ m) := by
    intro i
    rw [w365541 i]
    obtain ⟨a, b', ha, hb', w055743, hab⟩ := hf i
    obtain ⟨w158765, hae⟩ := w778010 w ha
    obtain ⟨hb2, hbe⟩ := w778010 w hb'
    let T'' : Fin n → Fin (Nat.card (w704610 w) + 1) := fun l => w835044 w (T l) (htne l)
    refine ⟨aeval (w662598 w) a * (∏ l, X (T'' l)) ^ m, aeval (w662598 w) b',
      w586498 (w981746 w158765 T'' m) w818222, w586498 hb2 (by omega), ?_, ?_⟩
    · exact fun h => w055743 (hbe.symm.trans h)
    · have e1 : aeval (v812463 w w) (aeval (w662598 w) b') * (f i * (∏ l, t l) ^ m) =
          aeval (v812463 w w) (aeval (w662598 w) a * (∏ l, X (T'' l)) ^ m) := by
        rw [hbe, map_mul, map_pow, map_prod, hae]
        simp only [aeval_X, T'', w720682]
        rw [← mul_assoc, hab]
      exact e1
  have w768197 : w056610.w906782 s P T' m 0 f' := by
    refine ⟨⟨?_, ?_, ?_, fun _ => w002415 _⟩, ?_, w714213⟩
    · change P.M + 1 ≤ s
      omega
    · rw [w790002]
      exact ht
    · intro l
      rw [w790002]
      exact hPx l
    · change m + 0 + (n + 1) ≤ s
      omega
  have w157548 : ∀ i, w287141 P m 0 (f' i) :=
    w709818 w960514 w634891 w hgen w107538 t htne w268762 f w619423
  have w502249 : AlgebraicIndependent ℚ fun i : Fin P.n => f' i.succ / f' 0 :=
    w161690 w619423 (pow_ne_zero m w268762)
  rcases w493937 s P T' m f' w768197 w157548 w502249 F (v812463 w w') (w329408 hspec) with hE | hH
  · exact Or.inl (w267444 (fun l => w523575 F w' l) hE)
  · right
    have h0 : P.w372658 (v812463 w w') = 0 := w579559 w hgen w107538 _
    rw [h0, mul_zero, zero_add] at hH
    exact hH

end w464641

open w464641 in
theorem w444343 : w464641 := by
  intro w351038 w188932 w960514 w634891 A e err w493937 g k _ _ θ V b hb n m T f w t hθ hg ht hw hf w619423 F _ _ _ x hx hxb
  have hgen : gen w = ⊤ := w835915 V θ hb hθ
  have w909316 : w502629 k V.v777681 n := w926249 t w ht hw hgen
  have w802162 : IsTranscendenceBasis ℚ t := w950963 t w ht hw hgen
  obtain ⟨w107538⟩ := w188932 _ n (w351038 k _ n w909316)
  have w684869 : Function.Injective T := fun l l' h => ht.injective (by simp only [t, h])
  have w715728 : n ≤ V.M + 1 := by simpa using Fintype.card_le_of_injective T w684869
  obtain ⟨w518276, w631577⟩ : ∃ w518276 : Option (Fin (V.M + 1)) → F,
      w518276 = fun o => o.elim (algebraMap k F θ) fun i => x i / x b := ⟨_, rfl⟩
  have hspec : w440010 w w518276 := w631577 ▸ w672583 V θ hb x hx hxb
  rcases w301640 w960514 w634891 w493937 w hgen (fun l => some (T l)) ht hw f hf w619423 w802162 w107538
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) (by omega) F w518276 hspec with hE | hH
  · left
    have hyT : (fun l => w518276 (some (T l))) = fun l => x (T l) / x b := by subst w631577; rfl
    rw [hyT] at hE
    exact hE
  · right
    have w372449 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hxy : Height.logHeight x ≤ Height.logHeight (v812463 w w518276) := by
      rw [← Height.logHeight_smul_eq_logHeight x (inv_ne_zero hxb)]
      refine w009673 w w518276 _ fun l hl => ⟨some l, ?_, ?_⟩
      · rw [Ne, w889050]
        intro hI
        apply hl
        have := hx.2 (X l) hI
        simp only [aeval_X] at this
        simp [this]
      · simp [w631577, div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right hxy w372449.le).trans hH

end w439130.w777336
