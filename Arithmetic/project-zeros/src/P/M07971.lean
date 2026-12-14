module

public import P.M65327
public import P.M23067
public import P.M19922
public import P.M59365
public import P.M67785
public import P.M94857
public import P.M62551
public import P.M74183
public import P.M70893

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w357961.w080701.w063112

private theorem w085377 {w : w883580.w178017} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {Γ : ι × κ → Type} [∀ p, Fintype (Γ p)] (F : ∀ p, w889322 w (Γ p))
    (X : w131897 → ∀ p, Γ p) (hX : w369767 X) :
    (w889322.v361912 F).Y X = (w889322.v361912 fun i => w889322.v361912 fun a => F (i, a)).Y (fun o i a => X o (i, a)) := by
  obtain ⟨hU, hI⟩ := (w834876 (E := fun p ω => X ω p)).mp hX
  have hx : ∀ p, w521195 ((F p).Y fun ω => X ω p) ∧ v050344 (fun ω => X ω p) ((F p).Y fun ω => X ω p) :=
    fun p => ⟨w755866 w.A.prod ((F p).mean _ (hU p)), (F p).fix _ (hU p)⟩
  obtain ⟨K, hK, hmem, -⟩ := w525773 hI hx
  exact hK.w010747 hmem

private theorem w126060 {ι : Type} {Q q : ι → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => w961946 a d := by
  constructor
  · intro a b hab
    funext α
    have := congrFun hab α
    simpa [w961946] using this
  · intro b
    refine ⟨fun α => b α - ((d α).val : ZMod (Q α)), ?_⟩
    funext α
    simp [w961946]

private theorem w492281 {N M : ℕ} {a b : ℝ} (ha : 0 ≤ a * Real.sqrt M) (hb : 0 ≤ b) :
    Real.sqrt (∑ _i : Fin N, (a * Real.sqrt M) ^ 2) ≤ (a + b) * Real.sqrt ((N * M : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq ha, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  have h1 := Real.sqrt_nonneg (N : ℝ)
  have h2 := Real.sqrt_nonneg (M : ℝ)
  nlinarith [mul_nonneg (mul_nonneg hb h1) h2]

theorem w027044 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → w189047} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ w480636 : ℝ}
    (N : ℕ) {ν : ℝ},
    w648824.w841544 sc → sc.e ≤ (sc.T ^ c)⁻¹ → w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).v364617 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → v477383.w142918 S S₁ w480636 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ N → (N : ℝ) ≤ S₁ → N * D ≤ S / 10 ^ 10 → R ^ 2 ≤ N → 1 ≤ ν + o → 1 ≤ Fintype.card σ →
    ∀ s : v568754 w sc h η P q D R o ε,
      w117493 s.y ≤ ν →
      ∃ s' : v568754 w sc h η (fun p : Fin N × σ => P p.2) (fun p : Fin N × σ => q p.2)
          (N * D + S₁ ^ 5 * Real.log S) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁)
          (Real.sqrt N * o + 1 / S₁) (ε + o₁ sc),
        s'.y = w486739 N s.y ∧ ∀ δ : ℝ, w648824.w974681 sc (w858600 h η P) s.y lo U δ →
          w648824.w974681 sc (w858600 h η fun p : Fin N × σ => P p.2) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ w480636 N ν hT hce hSup hP w100591 hz w922698 w229801 hr hRS
    w019488 w868476 w908310 hlo w431371 hUT hN1 w790653 w393929 w266954 w214521 w124047 s hν
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.w890057
  have hS : (100 : ℝ) ≤ S := hr.w414919
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have ho₁ : 0 ≤ o₁ sc := Real.rpow_nonneg (by linarith) _
  have w890316 := w772143 hr (by linarith) w790653 (by linarith) s.rat hν w266954 w214521
  refine ⟨⟨fun p => s.ζ p.2, fun p => s.good p.2, w486739 N s.y, w272972 (w018798 N) w890316, ?_⟩,
    rfl, ?_⟩
  · intro X hX
    have w114390 := (w623087.v361912 fun _ : Fin N => s.w305471).v663963 (w018798 N (q := q)) X hX
    have hε : 0 ≤ ε * Real.sqrt (Fintype.card σ) := by
      obtain ⟨E, -, -, hE, -⟩ := w945056 (Box q) ∅
      exact le_trans dist_nonneg (s.w305471 E hE)
    rw [w085377 (fun p : Fin N × σ => (s.ζ p.2).tow889322) X hX]
    refine le_trans w114390 ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    exact w492281 hε ho₁
  · intro δ hA Q _ hQq hQb J
    have w313408 : ∀ i : Fin N, Le w961946 (w889322.v361912 fun α => (J (i, α)).tow223076.tow889322) s.y
        (δ * Real.sqrt (Fintype.card σ)) := fun i =>
      hA (fun α => Q (i, α)) (fun α => hQq (i, α))
        (fun α => ⟨(hQb (i, α)).1, (hQb (i, α)).2.trans (by linarith)⟩) (fun α => J (i, α))
    have hδ : 0 ≤ δ * Real.sqrt (Fintype.card σ) := by
      obtain ⟨E, -, -, hE, -⟩ := w945056 ((∀ α, ZMod (Q ((⟨0, by omega⟩ : Fin N), α))) × Box q) ∅
      exact le_trans dist_nonneg ((w313408 ⟨0, by omega⟩).2 (fun o => (E o).1) (fun o => (E o).2) hE)
    have w114390 := w361091 (act := fun i => @w961946 σ (fun α => Q (i, α)) q)
      (F := fun i => w889322.v361912 fun α => (J (i, α)).tow223076.tow889322) (G := fun _ => s.y)
      (δ := fun _ => δ * Real.sqrt (Fintype.card σ)) w313408
    refine ⟨fun d => w126060 d, fun A X w611673 => ?_⟩
    have hA' : w369767 A := w812984 (E := A) (E' := X) w611673
    let sh : (∀ p : Fin N × σ, ZMod (Q p)) × (∀ p : Fin N × σ, ZMod (q p.2)) ≃
        (∀ p : Fin N × σ, ZMod (Q p)) × (∀ p : Fin N × σ, ZMod (q p.2)) :=
      { toFun := fun c => (w961946 c.1 c.2, c.2)
        invFun := fun c => (fun p => c.1 p - ((c.2 p).val : ZMod (Q p)), c.2)
        left_inv := fun c => by ext p <;> simp [w961946]
        right_inv := fun c => by ext p <;> simp [w961946] }
    have hB : w369767 fun o => w961946 (A o) (X o) :=
      w812984 (E := fun o => w961946 (A o) (X o)) (E' := X) (w523873 w611673 sh)
    let w144888 : (∀ p : Fin N × σ, ZMod (Q p)) × (∀ p : Fin N × σ, ZMod (q p.2)) ≃
        (∀ i : Fin N, ∀ α, ZMod (Q (i, α))) × (Fin N → Box q) :=
      { toFun := fun c => (fun i α => c.1 (i, α), w126839 N c.2)
        invFun := fun c => (fun p => c.1 p.1 p.2, fun p => c.2 p.1 p.2)
        left_inv := fun c => rfl
        right_inv := fun c => rfl }
    have w671918 := w523873 w611673 w144888
    have hn := w114390.2 (fun o i α => A o (i, α)) (fun o => w126839 N (X o)) w671918
    rw [w085377 (fun p : Fin N × σ => (J p).tow223076.tow889322) A hA',
      w085377 (fun p : Fin N × σ => (J p).tow223076.tow889322) _ hB]
    refine le_trans hn ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    exact w492281 hδ ho₁

end w920300.w502244
