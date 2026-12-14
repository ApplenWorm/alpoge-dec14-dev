module
public import P.M77306
public import P.M30483
public import P.M19182
public import P.M13903
public import P.M00621
public import P.M89008
public import P.M70171
public import P.M74183
public import P.M17797
public import P.M01722
public import P.M72875

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.w865716.w873249
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086 w883580.Field.w865716

namespace v052606

theorem w051669 {ι κ A : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [AddCommGroup A] [Fintype A] {E : w131897 → ι → A} (hE : w369767 E) {f : κ → ι}
    (hf : Function.Injective f) : w369767 (fun o γ => E o (f γ)) := by
  classical
  let φ : (ι → A) →+ (κ → A) :=
    { toFun := fun x γ => x (f γ), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y =>
    ⟨Function.extend f y 0, funext fun γ => hf.extend_apply y 0 γ⟩
  exact hE.comp (w904530 φ hφ)

theorem w842842 {Γ : Type} {i₁ i₂ : Fintype Γ} {E : w131897 → Γ} (h : @w369767 Γ i₁ E) : @w369767 Γ i₂ E := by
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  exact h

theorem w357030 {κ A : Type} [Fintype κ] [DecidableEq κ] (k₀ : κ) (hk : ∀ k, k = k₀)
    [AddCommGroup A] [Fintype A] {X : w131897 → A} (hX : w369767 X) : w369767 (fun o (_ : κ) => X o) := by
  let φ : A →+ (κ → A) := { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y => ⟨y k₀, funext fun k => by
    show y k₀ = y k
    rw [← hk k]⟩
  exact hX.comp (w904530 φ hφ)

def w265648 (n : ℕ) (w143865 : 0 < n) (T A : Type) [CommRing A] (s : A) :
    ((Fin n × T) ⊕ T → A) →+ (Fin n × T → A) where
  toFun x p := if (p.1 : ℕ) = 0 then x (Sum.inr p.2) + s * x (Sum.inl (⟨0, w143865⟩, p.2))
    else x (Sum.inl (⟨(p.1 : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.1.2⟩, p.2))
  map_zero' := by
    funext p
    simp
  map_add' x y := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> ring

theorem w768918 {n : ℕ} (w143865 : 0 < n) {T A : Type} [CommRing A] (s : A) (x : (Fin n × T) ⊕ T → A)
    (τ : T) : w265648 n w143865 T A s x (⟨0, w143865⟩, τ) = x (Sum.inr τ) + s * x (Sum.inl (⟨0, w143865⟩, τ)) := by
  simp [w265648]

theorem w207403 {n : ℕ} (w143865 : 0 < n) {T A : Type} [CommRing A] (s : A) (x : (Fin n × T) ⊕ T → A)
    (k : Fin n) (τ : T) (hk : (k : ℕ) ≠ 0) :
    w265648 n w143865 T A s x (k, τ) = x (Sum.inl (⟨(k : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩, τ)) := by
  simp [w265648, hk]

theorem w269797 (n : ℕ) (w143865 : 0 < n) (T A : Type) [CommRing A] (s : A) :
    Function.Surjective (w265648 n w143865 T A s) := by
  intro y
  refine ⟨Sum.elim (fun q => if h : (q.1 : ℕ) + 1 < n then y (⟨(q.1 : ℕ) + 1, h⟩, q.2) else 0)
    (fun τ => y (⟨0, w143865⟩, τ) - s * (if h : 0 + 1 < n then y (⟨0 + 1, h⟩, τ) else 0)), funext fun p => ?_⟩
  obtain ⟨k, τ⟩ := p
  by_cases h0 : (k : ℕ) = 0
  · have hk : k = ⟨0, w143865⟩ := Fin.ext h0
    subst hk
    rw [w768918]
    simp
  · rw [w207403 w143865 s _ k τ h0]
    have h1 : (k : ℕ) - 1 + 1 < n := by omega
    simp only [Sum.elim_inl, Fin.val_mk, dif_pos h1]
    exact congrArg y (Prod.ext (Fin.ext (by simp only [Fin.val_mk]; omega)) rfl)

theorem w677072 {d N m B Q u N₀ τ : ℝ} (hd : 0 ≤ d) (hN : 3 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (w290141 : Q ≤ B) (hBN : B ≤ N₀) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * m / N₀ + (d * (2 * N * m / B + N / u) + d / u) ≤ τ / 4 := by
  have w595136 : 0 ≤ N := by linarith
  have w671926 : 0 ≤ d * m / Q := by positivity
  have w416294 : 0 ≤ d / u := by positivity
  have w860464 : 4 * N * (d * m / Q) ≤ τ / 8 := by
    rw [show 4 * N * (d * m / Q) = 4 * N * d * m / Q by ring]
    exact h1
  have h2' : 8 * N * (d / u) ≤ τ := by
    rw [show 8 * N * (d / u) = 8 * N * d / u by ring]
    exact h2
  have e1 : d * m / N₀ ≤ d * m / Q :=
    div_le_div_of_nonneg_left (by positivity) hQ (w290141.trans hBN)
  have e2 : d * (2 * N * m / B) ≤ 2 * N * (d * m / Q) := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show 2 * N * (d * m / Q) = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ w290141
  have w694113 : d * (N / u) = N * (d / u) := by ring
  have w456038 := mul_nonneg (sub_nonneg.2 hN) w671926
  have w475049 := mul_nonneg (sub_nonneg.2 hN) w416294
  rw [mul_add, w694113]
  nlinarith

theorem w809010 {d N m Q M τ : ℝ} (hd : 0 ≤ d) (hN : 1 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (w187120 : Q ≤ M)
    (h1 : 4 * N * d * m / Q ≤ τ / 8) : d * m / M ≤ τ / 4 := by
  have w671926 : 0 ≤ d * m / Q := by positivity
  have w860464 : 4 * N * (d * m / Q) ≤ τ / 8 := by
    rw [show 4 * N * (d * m / Q) = 4 * N * d * m / Q by ring]
    exact h1
  have e1 : d * m / M ≤ d * m / Q := div_le_div_of_nonneg_left (by positivity) hQ w187120
  have w456038 := mul_nonneg (sub_nonneg.2 hN) w671926
  nlinarith

theorem w092531 {d N x Q τ : ℝ} (hd : 1 ≤ d) (hN : 1 ≤ N) (hx : 0 ≤ x) (hQ : 0 < Q) (hτ : τ ≤ 1)
    (h1 : 4 * N * d * x / Q ≤ τ / 8) : x ≤ Q := by
  have w860464 : 4 * N * d * (x / Q) ≤ τ / 8 := by
    rw [show 4 * N * d * (x / Q) = 4 * N * d * x / Q by ring]
    exact h1
  have w671926 : 0 ≤ x / Q := by positivity
  have w070265 : 1 ≤ N * d := by nlinarith
  have hle : x / Q ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 w070265) w671926]
  rwa [div_le_one hQ] at hle

theorem w992493 (sc : w816080) : sc.τ ≤ 1 := by
  have hT : 0 < sc.T := by linarith [sc.w487912]
  have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.w126749.le hT.le
  have h1 : sc.e / sc.T ≤ 1 := by
    rw [div_le_one hT]
    have h2 : 1 / sc.T ≤ 1 := by
      rw [div_le_one hT]
      linarith [sc.w487912]
    linarith [sc.w174030, sc.w487912]
  exact sc.w840497.trans (pow_le_one₀ h0 h1)

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

theorem w282440 : (G.w005243 : ℝ) ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ c ^ 4 := one_le_pow₀ G.law.one_le
  have h2 : (1 : ℝ) ≤ G.w212115 := G.w992280
  have hq : (0 : ℝ) ≤ G.w005243 := Nat.cast_nonneg _
  calc (G.w005243 : ℝ) = 1 * 1 * G.w005243 := by ring
    _ ≤ c ^ 4 * G.w212115 * G.w005243 := by gcongr
    _ ≤ G.B₀ := G.w761746

theorem w566953 (a : ℕ) : G.B₀ ≤ (G.q₀ : ℕ) ^ a * G.B₀ :=
  Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)

theorem w614753 (w143865 : 0 < G.n) :
    w369767 (G.X 0) ∧ Indep (G.X 0) (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, w143865⟩} => G.X j ω), G.Z ω)) ∧
      Loc (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, w143865⟩} => G.X j ω), G.Z ω)) := by
  classical
  have hW := w063112.w523873 G.w405995 ((Equiv.prodCongr (Equiv.piSplitAt (⟨0, w143865⟩ : Fin G.n)
    (fun k : Fin G.n => w778835 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (k : ℕ) - 1)) * G.B₀)))
    (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  obtain ⟨hX, -, hI⟩ := (w250976 (E := G.X 0) (E' := fun ω =>
    ((fun j : {j : Fin G.n // j ≠ ⟨0, w143865⟩} => G.X j ω),
      (G.Z ω, G.R ω, fun j : Fin G.N => (G.w007812 j ω, G.w065886 j ω))))).1 hW
  have hf : w704569 (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, w143865⟩} => G.X j ω), G.Z ω)) (fun ω =>
      ((fun j : {j : Fin G.n // j ≠ ⟨0, w143865⟩} => G.X j ω),
        (G.Z ω, G.R ω, fun j : Fin G.N => (G.w007812 j ω, G.w065886 j ω)))) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => x.2.1) h
    exact Prod.ext h1 h2
  exact ⟨hX, hI.mono (fun _ _ h => h) hf, Loc.w966344 hI.2.1 hf⟩

end v052606

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w148042 (w : w883580.Field.v690086.w178017 L) {sc : w816080} (G : w865716 (w.v072991 1) w.w809109) {c : ℕ} {g : w566519}
    {p₀ : v921748 L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (w143865 : 0 < G.n) :
    ∀ P ∈ sc.ω.S, ∃ E : Fin G.n × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n),
      w.w356504 P sc.n (sc.τ / 4) E (fun α : Fin G.n => G.w641148 α) := by
  classical
  intro P hP
  have hP' : P ∈ w.w467740 := hF.w654594.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hQ : (0 : ℝ) < G.w005243 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have w290141 := v052606.w282440 G
  have w110546 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
    haveI := (w.v072991 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have hh : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.w005243 : ℝ) ≤
      sc.τ / 8 := by
    rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
    exact hF.w059889 P hP
  have hN1 : (1 : ℝ) ≤ (G.n : ℝ) + 1 := by linarith [(Nat.cast_nonneg G.n : (0 : ℝ) ≤ G.n)]
  have w710219 : (P : ℕ) ^ sc.n ≤ G.w005243 := by
    have h := v052606.w092531 w110546 hN1 (Nat.cast_nonneg _) hQ (v052606.w992493 sc) hh
    exact_mod_cast h
  have w302449 : G.w005243 ≤ G.B₀ := by exact_mod_cast w290141
  have hrd : ∀ x : 𝓞 L, w.w293067 P sc.n x = w.w834790 P hP' sc.n x := fun x => by
    simp only [w178017.w293067, dif_pos hP']
    rfl
  rcases Nat.lt_or_ge G.n 2 with hn1 | hn2
  ·
    have w551916 : (P : ℕ) ^ sc.n ≤ G.M 0 := w710219.trans (w302449.trans (v052606.w566953 G _))
    have w416294 := G.w792467 (Nat.zero_le G.n)
    have hUc : w369767 fun o (_ : Fin G.n) => w909024 (w.v072991 1) (G.M 0) (G.w641148 0 o) :=
      v052606.w357030 ⟨0, w143865⟩ (fun k => Fin.ext (by have := k.2; simp only [Fin.val_mk]; omega)) w416294
    obtain ⟨E, w904687, w748464⟩ := w.w715382 hP' sc.n (q := fun _ : Fin G.n => G.M 0) (G.M 0) w551916
      (fun _ => le_rfl) (fun _ o => w909024 (w.v072991 1) (G.M 0) (G.w641148 0 o)) hUc
    refine ⟨E, w904687, fun α τ' => ?_⟩
    have hα : (α : ℕ) = 0 := by have := α.2; omega
    have w573381 : ∀ o, w136914 (w.v072991 1) (w909024 (w.v072991 1) (G.M 0) (G.w641148 0 o)) = G.w641148 α o := fun o => by
      rw [hα]
      exact congrFun (G.w058114 (Nat.zero_le G.n)) o
    have hM : (G.w005243 : ℝ) ≤ (G.M 0 : ℕ) := by exact_mod_cast w302449.trans (v052606.w566953 G _)
    calc v780494 (fun o => E (α, τ') o ≠ w.w293067 P sc.n (τ' • G.w641148 α o))
        = v780494 (fun o => E (α, τ') o ≠ w.w293067 P sc.n (τ' • w136914 (w.v072991 1) (w909024 (w.v072991 1) (G.M 0) (G.w641148 0 o)))) :=
          congrArg v780494 (funext fun o => by rw [w573381 o])
      _ ≤ _ := w748464 α τ'
      _ ≤ sc.τ / 4 := v052606.w809010 (by positivity) hN1 (by positivity) hQ hM hh
  ·
    obtain ⟨ρ, hρ⟩ : ∃ ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ sc.n), ρ = w.w834790 P hP' sc.n := ⟨_, rfl⟩
    have w914835 : ∀ x : 𝓞 L, w.w293067 P sc.n x = ρ x := fun x => by rw [hρ]; exact hrd x
    obtain ⟨E₀, w636585, hpr⟩ := G.w162468 (Nat.zero_le G.n) ((P : ℕ) ^ sc.n)
    have hU := v052606.w051669 w636585 (Fin.succ_injective G.n)
    have w833458 := w418774 (w.w564355 P hP') ρ (w.v072991 1) hU
    obtain ⟨hX, hXZ, w512847⟩ := v052606.w614753 G w143865
    have w624311 : (P : ℕ) ^ sc.n ≤ (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - 0 - 1)) * G.B₀ :=
      w710219.trans (w302449.trans (v052606.w566953 G _))
    have ht : ∀ β : Fin G.n × (L ≃ₐ[ℚ] L), w704569 (fun ω => w690271 ρ β.2 (G.w641148 ((β.1 : ℕ) + 1) ω))
        (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, w143865⟩} => G.X j ω), G.Z ω)) := by
      intro β ω ω' h
      have hX1 := congrArg Prod.fst h
      have w081952 := congrArg Prod.snd h
      have hb := G.w148365 (k := (β.1 : ℕ) + 1) (by have := β.1.2; omega)
      have hb' := hb ω ω' (Prod.ext (funext fun j => congrFun hX1 ⟨j.1, fun he => by
        have h1 := j.2
        have h2 := congrArg Fin.val he
        simp only [Fin.val_mk] at h2
        omega⟩) w081952)
      exact congrArg (w690271 ρ β.2) hb'
    obtain ⟨E', w783851, w182623, w423923⟩ := w452541 w512847 w624311 (w.v072991 1) (w690271 ρ)
      (w459325 (w.w564355 P hP') ρ (w.v072991 1)) hX hXZ ht
      (E := fun β o => w099053 (w.v072991 1) (w690271 ρ) (E₀ o β.1.succ) β.2) (by convert w833458)
    have w213213 : ∀ β : Fin G.n × (L ≃ₐ[ℚ] L),
        v780494 (fun o => E' (Sum.inl β) o ≠ w690271 ρ β.2 (G.w641148 ((β.1 : ℕ) + 1) o)) ≤
          (Fintype.card w.D : ℝ) * (2 * ((G.n : ℝ) + 1) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / G.B₀ +
            ((G.n : ℝ) + 1) / G.u) := by
      intro β
      refine le_trans (w182623 β) (le_trans (w357961.w080701.v724198.w344807 fun o ho =>
        ⟨β.1.succ, by simp, fun heq => ho ?_⟩) hpr)
      show w099053 (w.v072991 1) (w690271 ρ) (E₀ o β.1.succ) β.2 = w690271 ρ β.2 (G.w641148 ((β.1 : ℕ) + 1) o)
      rw [heq, w634148]
      simp [w865716.w299127]
    have w360284 : (3 : ℝ) ≤ (G.n : ℝ) + 1 := by
      have : (2 : ℝ) ≤ G.n := by exact_mod_cast hn2
      linarith
    have hBN : (G.B₀ : ℝ) ≤ (((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - 0 - 1)) * G.B₀ : ℕ) : ℝ) := by
      exact_mod_cast v052606.w566953 G _
    have htop := v052606.w677072 (by positivity) w360284 (by positivity) hQ hu w290141 hBN hh hF.w432583
    refine ⟨fun p o => v052606.w265648 G.n w143865 (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
      (fun i => E' i o) p, ?_, fun α τ' => ?_⟩
    · refine v052606.w842842 (w783851.comp (w904530 _
        (v052606.w269797 G.n w143865 (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n)))))
    · have w671926 : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) /
          (((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - 0 - 1)) * G.B₀ : ℕ) : ℝ) := by positivity
      have w416294 : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) / G.u := by positivity
      by_cases h0 : (α : ℕ) = 0
      · have hα : α = ⟨0, w143865⟩ := Fin.ext h0
        subst hα
        refine le_trans (w357961.w080701.v724198.w344807 (B := fun o =>
          E' (Sum.inr τ') o ≠ w690271 ρ τ' (w136914 (w.v072991 1) (G.X 0 o)) ∨
            (E' (Sum.inl (⟨0, w143865⟩, τ')) o ≠ w690271 ρ τ' (G.w641148 (0 + 1) o) ∨
              G.w641148 0 o ≠ w136914 (w.v072991 1) (G.X 0 o) + (G.s : 𝓞 L) * G.w641148 (0 + 1) o)) fun o ho => ?_)
          ((w357961.w080701.w181844.w278166
            (le_trans (w357961.w080701.v724198.w344807 fun o h => ⟨τ', h⟩) w423923)
            (w357961.w080701.w181844.w278166 (w213213 (⟨0, w143865⟩, τ')) (G.w622658 w143865))).trans htop)
        by_contra hno
        push_neg at hno
        obtain ⟨h1, h2, h3⟩ := hno
        apply ho
        show v052606.w265648 G.n w143865 (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
          (fun i => E' i o) (⟨0, w143865⟩, τ') = w.w293067 P sc.n (τ' • G.w641148 0 o)
        rw [v052606.w768918, h1, h2, w914835, h3, ← w414598]
        simp only [map_add, map_mul, map_natCast]
      · have w578897 : (α : ℕ) - 1 < G.n := lt_of_le_of_lt (Nat.sub_le _ _) α.2
        refine le_trans (w357961.w080701.v724198.w344807 (B := fun o =>
          E' (Sum.inl (⟨(α : ℕ) - 1, w578897⟩, τ')) o ≠
            w690271 ρ τ' (G.w641148 (((⟨(α : ℕ) - 1, w578897⟩ : Fin G.n) : ℕ) + 1) o)) fun o ho w713276 => ho ?_)
          ((w213213 (⟨(α : ℕ) - 1, w578897⟩, τ')).trans (by linarith))
        show v052606.w265648 G.n w143865 (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
          (fun i => E' i o) (α, τ') = w.w293067 P sc.n (τ' • G.w641148 α o)
        rw [v052606.w207403 w143865 _ _ α τ' h0, w713276, w914835, w414598]
        have hs : (α : ℕ) - 1 + 1 = α := by omega
        simp only [Fin.val_mk, hs]

end w883580.Field.w865716.w873249
