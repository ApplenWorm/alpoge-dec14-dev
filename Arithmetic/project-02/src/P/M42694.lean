import P.M47033
import P.M09025
import P.M88851
import P.M40704
import P.M09082
import P.M85252
import P.M15894

noncomputable section
namespace w439130.Flat.One
open w357961 w357961.w560388.w846893 MvPolynomial NumberField v896959 w439130.w906888
open w439130.w000119
open w439130.w000119.w851393 (w293803 w724118)
open w357961.w080701 (w702044)

namespace w154991

section w626514

theorem w152924 {r : ℕ} (f : v943885 r) (s l m : ℕ) (hg : 0 < f.w464261 s l m) :
    (f.w464261 s l m : ℝ) ≤ (w355979 m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e) - (f.e + m + 1) := by
  unfold v943885.w464261 at hg ⊢
  have h1 : f.e + m + 1 ≤ w355979 m * ((f.e - 1) * l - s * f.e) := by omega
  have h2 : s * f.e ≤ (f.e - 1) * l := by
    by_contra h
    rw [Nat.sub_eq_zero_of_le (by omega), mul_zero] at h1
    omega
  have he : 1 ≤ f.e := by
    by_contra h
    rw [show f.e = 0 by omega] at h2 h1
    simp at h1
  rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub he]
  push_cast
  linarith

theorem w821780 {r : ℕ} (hr : 1 ≤ r) (f : v943885 r) : 1 ≤ f.e ∧ f.e ≤ r ^ 2 := by
  rcases f with ⟨j, _ | i⟩
  · simp only [v943885.e, Option.elim]
    exact ⟨hr, by nlinarith⟩
  · simp only [v943885.e, Option.elim]
    exact ⟨by omega, i.2⟩

end w626514

section Ring
variable {p : ℕ} [Fact p.Prime] {ι : Type} {m : ℕ}

theorem w413573 {I : Submodule (w702044 p) (v129527 (w702044 p) (w651650 ι m))} {a b : ℝ} {x H : v129527 (w702044 p) (w651650 ι m)}
    (hx : x ∈ I * w271546 p (w651650 ι m) (w702044 p) 1 a) (hH : H ∈ w271546 p (w651650 ι m) (w702044 p) 1 b) :
    H * x ∈ I * w271546 p (w651650 ι m) (w702044 p) 1 (a + b) := by
  refine Submodule.mul_induction_on hx (fun i hi n hn => ?_) (fun x y hx hy => ?_)
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [add_comm]; exact w294710 hH hn)
  · rw [mul_add]
    exact add_mem hx hy

theorem w243780 (y : ι) (C : ℕ) :
    w899055 p (m + 1) (X y ^ C : MvPolynomial ι ℤ) = w199037 p (w651650 ι m) (w702044 p) (X y) ^ C := by
  simp [w899055, map_pow]

theorem w744804 (y : ι) :
    w199037 p (w651650 ι m) (w702044 p) (X y) = (w317477 p (w651650 ι m) (w702044 p) y).coeff 0 ^ p ^ m := by
  simp [w199037, w651650]

end Ring

section Part
variable {p : ℕ} [Fact p.Prime] {r s l m k : ℕ}

theorem w021222 {N₀ D : ℕ} (hN : N₀ ≤ p ^ m * D) :
    ((p ^ m * D - N₀ : ℕ) : ℝ) / p ^ m + (N₀ : ℝ) / p ^ m = D := by
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [Nat.cast_sub hN, ← add_div]
  push_cast
  field_simp
  ring

theorem w143247 (hr : 1 ≤ r) (f : v943885 r) (hk : 4 * (r ^ 2 + 2) * w839360 s l m + 1 ≤ k)
    (P : v129527 (w702044 p) (w158898 2 (m + 1))) (N₀ : ℕ)
    (hP : P ∈ w922033 p (w702044 p) m (fun j => (v485831 j : v608917 p)) (r ^ 2) l (w355979 m) s)
    (hhom : P.IsWeightedHomogeneous (w724118 p (w158898 2 (m + 1))) N₀) :
    w011663 p (m + 1) k v943885.v748800 (v668546 r) (X (.inr (f, 2)) ^ w839360 s l m)
      (fun _ : Unit => X (.inr (f, 0)) ^ f.w464261 s l m) (fun _ => f.w464261 s l m * f.v668546 0) Finset.univ
      (v258190 s l m + w839360 s l m * f.v668546 2)
      (ev (w702044 p) (w158898 2 (m + 1)) (fun i => w317477 p (fun _ : w667447 r => m + 1) (w702044 p) (.inl i)) P) := by
  classical
  haveI : CharP (w702044 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨he1, w270717⟩ := w821780 hr f
  by_cases hP0 : P = 0
  · subst hP0
    rw [w011663, map_zero, mul_zero]
    exact zero_mem _
  have hPdeg : P ∈ w271546 p _ (w702044 p) 1 (v258190 s l m : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * ((w355979 m : ℝ) * ((l : ℝ) + s))) = (v258190 s l m : ℝ) := by
      unfold v258190
      push_cast
      ring
    rwa [he] at h
  have hframe : P ∈ w579027 p (w702044 p) m (v485831 f.1 : v608917 p) f.e
      ((w355979 m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e)) := by
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h f.1 f.e he1 w270717
  obtain ⟨w106157, w883164⟩ := w439130.w906888.w042895.w851393.w109747.w491473 hhom
  have hN : N₀ ≤ p ^ m * v258190 s l m := w883164 _ hP0 hPdeg
  have hW := w439130.w000119.w851393.w363238
  obtain ⟨w, hw1, w503105⟩ := w003493 (K := w702044 p) (ι := w667447 r) (m := m) w439130.w000119.w851393.w001938
    (w317477 p (w651650 (w667447 r) m) (w702044 p) (.inr (f, 2)))
  set c := (w317477 p (w651650 (w667447 r) m) (w702044 p) (.inr (f, 2))).coeff 0 ^ (m + 1) with w839225
  set θ : WittVector p (w702044 p) := (v485831 f.1 : v608917 p) with hθ
  set L := WittVector.teichmuller p c * w317477 p (w651650 (w667447 r) m) (w702044 p) (.inl 0) with w842274
  set U := w317477 p (w651650 (w667447 r) m) (w702044 p) (.inr (f, 1)) * w with w119769
  set x : w300491 p (Fin 2) (w090445 p (m + 1) (w667447 r)) :=
    ![L, WittVector.map C θ * L + w317477 p (w651650 (w667447 r) m) (w702044 p) (.inr (f, 0)) ^ f.e * U] with w099048
  set e : w300491 p (Fin 2) (w090445 p (m + 1) (w667447 r)) := ![0, Flat.symbol p (m + 1) f.v748800 * w] with w768611
  have w269974 : c ^ N₀ * ev (w702044 p) (w158898 2 (m + 1)) (fun i => w317477 p (fun _ : w667447 r => m + 1) (w702044 p) (.inl i)) P =
      ev (w702044 p) (w158898 2 (m + 1)) (x + e) P := by
    rw [← w439130.w000119.w851393.w039448 p (w702044 p) (w158898 2 (m + 1)) _
      (fun i => w317477 p (fun _ : w667447 r => m + 1) (w702044 p) (.inl i)) c N₀ P hhom]
    refine congrArg (fun g => g P) (w480998 (K := w702044 p) (dep := w158898 2 (m + 1))
      (z := fun i => WittVector.teichmuller p c * w317477 p (fun _ : w667447 r => m + 1) (w702044 p) (.inl i))
      (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, L, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := w485588 (p := p) (m := m) f w hw1
      simp only [x, e, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show w158898 2 (m + 1) 1 = m + 1 from rfl]
      refine hs.trans (congrArg (WittVector.truncate (m + 1)) ?_)
      simp only [L, U, θ]
      ring
  have w462571 : w899055 p (m + 1) (X (.inr (f, 2)) ^ w839360 s l m : MvPolynomial (w667447 r) ℤ) =
      c ^ (p ^ m * v258190 s l m - N₀) * c ^ N₀ := by
    rw [w243780, w744804, ← pow_add, Nat.sub_add_cancel hN, w839225, ← pow_mul, ← pow_mul]
    congr 1
    unfold w839360
    ring
  have w167635 : ∀ (ω : w667447 r → ℝ), (∀ l, 0 ≤ ω l) → ∀ Λ : ℝ,
      (m + 1) * ω (.inr (f, 2)) + ω (.inl 0) ≤ Λ →
      f.e * ω (.inr (f, 0)) + ω (.inr (f, 1)) + m * ω (.inr (f, 2)) ≤ Λ →
      ω (.inr (f, 2)) + max (ω (.inl 1)) (ω (.inl 0)) + m * ω (.inr (f, 2)) ≤ Λ →
      c ∈ w271546 p (w651650 (w667447 r) m) (w702044 p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) ∧
      w366165 p (w702044 p) (w667447 r) m ω Λ L ∧ w366165 p (w702044 p) (w667447 r) m ω Λ (x 1) ∧
      w366165 p (w702044 p) (w667447 r) m ω Λ (e 1) := by
    intro ω hω Λ hL hY w512847
    have hn := w366165.w317477 (p := p) (K := w702044 p) (m := m) hW hω (.inr (f, 2))
    have w301582 := w503105 ω _ (hω _) hω hn
    have hc : c ∈ w271546 p (w651650 (w667447 r) m) (w702044 p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) := by
      have := w539713 hn.v925346 (m + 1)
      rw [mul_div_assoc]
      push_cast at this
      exact this
    have h0 := hω (.inr (f, 2))
    have hm0 : 0 ≤ (m : ℝ) * ω (.inr (f, 2)) := mul_nonneg (Nat.cast_nonneg _) h0
    have hc1 : 0 ≤ ((m : ℝ) + 1) * ω (.inr (f, 2)) := by positivity
    have hLc := (w366165.w742607 hW hω hc1 hc).mul hW hω hc1 (hω _) (w366165.w317477 hW hω (.inl 0))
    have w395747 := (w366165.w317477 (p := p) (K := w702044 p) (m := m) hW hω (.inr (f, 0))).pow hW hω (hω _) f.e
    have hUc := (w366165.w317477 (p := p) (K := w702044 p) (m := m) hW hω (.inr (f, 1))).mul hW hω (hω _) hm0 w301582
    have w925119 : 0 ≤ (f.e : ℝ) * ω (.inr (f, 0)) := mul_nonneg (Nat.cast_nonneg _) (hω _)
    have hY' := w395747.mul hW hω w925119 (add_nonneg (hω _) hm0) hUc
    have w257143 := (w366165.const (ι := w667447 r) (m := m) hW hω θ).mul hW hω le_rfl (add_nonneg hc1 (hω _)) hLc
    have hx1 := w257143.add hW hω (add_nonneg le_rfl (add_nonneg hc1 (hω _))) (add_nonneg w925119 (add_nonneg (hω _) hm0)) hY'
    have w047094 := (w366165.const (ι := w667447 r) (m := m) hW hω θ).mul hW hω le_rfl (hω _)
      (w366165.w317477 hW hω (.inl 0))
    have w745081 := (w366165.w317477 (p := p) (K := w702044 p) (m := m) hW hω (.inl 1)).v121055 hW hω (hω _) (add_nonneg le_rfl (hω _)) w047094
    have hnl := hn.mul hW hω (hω _) (le_max_of_le_left (hω _)) w745081
    have hYE := w395747.mul hW hω w925119 (hω _) (w366165.w317477 hW hω (.inr (f, 1)))
    have hZ' := (hnl.v121055 hW hω (add_nonneg (hω _) (le_max_of_le_left (hω _))) (add_nonneg w925119 (hω _)) hYE).mul hW hω
      (le_max_of_le_right (add_nonneg w925119 (hω _))) hm0 w301582
    simp only [zero_add] at hx1 hZ'
    refine ⟨hc, hLc.mono (by linarith), hx1.mono (max_le (by linarith) (by linarith)), ?_⟩
    have w577773 : w366165 p (w702044 p) (w667447 r) m ω Λ (Flat.symbol p (m + 1) f.v748800 * w) := by
      rw [w342553, ← map_intCast (WittVector.map (p := p) (C : w702044 p →+* w090445 p (m + 1) (w667447 r))) (v485831 f.1)]
      refine hZ'.mono ?_
      have h1 : max (ω (.inr (f, 2)) + max (ω (.inl 1)) (ω (.inl 0)))
          ((f.e : ℝ) * ω (.inr (f, 0)) + ω (.inr (f, 1))) ≤ Λ - m * ω (.inr (f, 2)) :=
        max_le (by linarith) (by linarith)
      linarith
    exact w577773
  have hX := w021222 (p := p) (m := m) hN
  have w966046 : 0 ≤ ((p ^ m * v258190 s l m - N₀ : ℕ) : ℝ) / p ^ m := by positivity
  have w597482 : 0 ≤ (N₀ : ℝ) / p ^ m := by positivity
  have hA1 : f.e + 2 * m + 2 ≤ 4 * (r ^ 2 + 2) * (m + 1) := by nlinarith [w270717]
  have w578897 : ((f.e + 2 * m + 2 : ℕ) : ℝ) * v258190 s l m ≤ k := by
    have h := Nat.mul_le_mul_right (v258190 s l m) hA1
    have h' : 4 * (r ^ 2 + 2) * (m + 1) * v258190 s l m = 4 * (r ^ 2 + 2) * w839360 s l m := by
      unfold w839360
      ring
    exact_mod_cast (show (f.e + 2 * m + 2) * v258190 s l m ≤ k by omega)
  push_cast at w578897
  have hD0 : (0 : ℝ) ≤ v258190 s l m := Nat.cast_nonneg _
  have w313712 : ∀ l : w667447 r, (0 : ℝ) ≤ (1 : w667447 r → ℝ) l := fun _ => zero_le_one
  obtain ⟨hc1, w831488, w420780, w081952⟩ := w167635 1 w313712 (f.e + m + 2)
    (by simp only [Pi.one_apply, mul_one]; linarith) (by simp only [Pi.one_apply, mul_one]; linarith)
    (by simp only [Pi.one_apply, mul_one, max_self]; linarith)
  have hrel : (f.e : ℝ) * f.v668546 0 + f.v668546 1 = f.v668546 2 + 1 := by exact_mod_cast w878086 f
  have hwt : ∀ l : w667447 r, (0 : ℝ) ≤ (v668546 r l : ℝ) := fun _ => Nat.cast_nonneg _
  obtain ⟨w351557, w635146, w803509, w193155⟩ := w167635 (fun l => (v668546 r l : ℝ)) hwt ((m + 1) * f.v668546 2 + 1)
    (by simp only [v668546, Sum.elim_inl, Sum.elim_inr]; push_cast; linarith)
    (by simp only [v668546, Sum.elim_inl, Sum.elim_inr]; linarith)
    (by simp only [v668546, Sum.elim_inl, Sum.elim_inr, max_self]; push_cast; linarith)
  have w382668 : ∀ (ω : w667447 r → ℝ), (∀ l, 0 ≤ ω l) → ∀ Λ : ℝ, 0 ≤ Λ →
      c ∈ w271546 p (w651650 (w667447 r) m) (w702044 p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) →
      w366165 p (w702044 p) (w667447 r) m ω Λ L → w366165 p (w702044 p) (w667447 r) m ω Λ (x 1) →
      w366165 p (w702044 p) (w667447 r) m ω Λ (e 1) →
      c ^ (p ^ m * v258190 s l m - N₀) * w293803 p (w702044 p) m P x e ∈ w271546 p (w651650 (w667447 r) m) (w702044 p) ω
        ((p ^ m * v258190 s l m - N₀ : ℕ) * ((m + 1) * ω (.inr (f, 2)) / p ^ m) + Λ * ((N₀ : ℝ) / p ^ m)) := by
    intro ω hω Λ hΛ hc hL hx1 he1
    have w800715 := w439130.w000119.w851393.w646540 p (w702044 p) (w651650 (w667447 r) m) m ω P x e Λ _ hΛ hω ?_ w106157
    · exact w294710 (w539713 hc _) w800715
    · intro i j hj
      fin_cases i
      · refine ⟨hL j hj, ?_⟩
        show (e 0).coeff j ∈ _
        rw [show e 0 = 0 from rfl, WittVector.zero_coeff]
        exact zero_mem _
      · exact ⟨hx1 j hj, he1 j hj⟩
  obtain ⟨R, hR⟩ : ∃ R, w293803 p (w702044 p) m P x e =
      w199037 p (w651650 (w667447 r) m) (w702044 p) (X (.inr (f, 0))) ^ f.w464261 s l m * R := by
    by_cases hg : 0 < f.w464261 s l m
    · have h := w807559 (K := w702044 p) (ι := w667447 r) (m := m) θ f.e
        ((w355979 m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e)) P (.inr (f, 0)) L U e (f.w464261 s l m) hframe
        (w152924 f s l m hg)
      rw [w099048]
      exact h
    · exact ⟨w293803 p (w702044 p) m P x e, by rw [show f.w464261 s l m = 0 by omega, pow_zero, one_mul]⟩
  have w931161 : c ^ (p ^ m * v258190 s l m - N₀) * w293803 p (w702044 p) m P x e =
      w199037 p (w651650 (w667447 r) m) (w702044 p) (X (.inr (f, 0))) ^ f.w464261 s l m *
        (c ^ (p ^ m * v258190 s l m - N₀) * R) := by
    rw [hR]
    ring
  have hR1 : c ^ (p ^ m * v258190 s l m - N₀) * R ∈ w271546 p (w651650 (w667447 r) m) (w702044 p) 1 (k : ℝ) := by
    have w190203 := w382668 1 w313712 ((f.e : ℝ) + m + 2) (by positivity) hc1
    have w094685 := w190203 w831488
    have w423175 := w094685 w420780
    have hq3 := w423175 w081952
    have h := w617585 (K := w702044 p) (ι := w667447 r) (m := m) (.inr (f, 0)) (f.w464261 s l m) 1 _ w931161 hq3
    refine w579604 h ?_
    simp only [Pi.one_apply, mul_one]
    have hg0 : (0 : ℝ) ≤ f.w464261 s l m := Nat.cast_nonneg _
    have hsplit : ((p ^ m * v258190 s l m - N₀ : ℕ) : ℝ) * ((m + 1) / p ^ m) =
        (m + 1) * (((p ^ m * v258190 s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    have key : ((m : ℝ) + 1) * (((p ^ m * v258190 s l m - N₀ : ℕ) : ℝ) / p ^ m) +
        ((f.e : ℝ) + m + 2) * ((N₀ : ℝ) / p ^ m) ≤ k := by
      have h1 : ((m : ℝ) + 1) * (((p ^ m * v258190 s l m - N₀ : ℕ) : ℝ) / p ^ m) +
          ((f.e : ℝ) + m + 2) * ((N₀ : ℝ) / p ^ m) ≤ ((f.e : ℝ) + 2 * m + 2) *
            ((((p ^ m * v258190 s l m - N₀ : ℕ) : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m) := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (f.e : ℝ) + m + 1) w966046,
          mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) w597482]
      rw [hX] at h1
      linarith
    linarith
  have w675626 : c ^ (p ^ m * v258190 s l m - N₀) * R ∈ w271546 p (w651650 (w667447 r) m) (w702044 p)
      (fun l => (v668546 r l : ℝ)) (((v258190 s l m + w839360 s l m * f.v668546 2 : ℕ) : ℝ) -
        ((f.w464261 s l m * f.v668546 0 : ℕ) : ℝ)) := by
    have h := w617585 (K := w702044 p) (ι := w667447 r) (m := m) (.inr (f, 0)) (f.w464261 s l m) (fun l => (v668546 r l : ℝ)) _ w931161
      (w382668 _ hwt (((m : ℝ) + 1) * f.v668546 2 + 1) (by positivity) w351557 w635146 w803509 w193155)
    refine w579604 h ?_
    simp only [v668546, Sum.elim_inr]
    have hsplit : ((p ^ m * v258190 s l m - N₀ : ℕ) : ℝ) * ((m + 1) * (f.v668546 2 : ℝ) / p ^ m) =
        (m + 1) * f.v668546 2 * (((p ^ m * v258190 s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    unfold w839360
    push_cast
    have w238543 : (0 : ℝ) ≤ f.v668546 2 := Nat.cast_nonneg _
    have key : ((m : ℝ) + 1) * f.v668546 2 * (((p ^ m * v258190 s l m - N₀ : ℕ) : ℝ) / p ^ m) +
        (((m : ℝ) + 1) * f.v668546 2 + 1) * ((N₀ : ℝ) / p ^ m) ≤
          v258190 s l m + (m + 1) * v258190 s l m * f.v668546 2 := by
      have h1 : ((m : ℝ) + 1) * f.v668546 2 * (((p ^ m * v258190 s l m - N₀ : ℕ) : ℝ) / p ^ m) +
          (((m : ℝ) + 1) * f.v668546 2 + 1) * ((N₀ : ℝ) / p ^ m) =
            ((m : ℝ) + 1) * f.v668546 2 * ((((p ^ m * v258190 s l m - N₀ : ℕ) : ℝ) / p ^ m) +
              (N₀ : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m := by ring
      rw [h1, hX]
      nlinarith
    linarith
  have w732115 : ((N₀ : ℝ) / p ^ m) ≤ k := by
    have h1 : (v258190 s l m : ℝ) ≤ ((f.e : ℝ) + 2 * m + 2) * v258190 s l m := by nlinarith
    linarith
  have w121965 : ∀ j ≤ m, w.coeff j ∈ w271546 p (w651650 (w667447 r) m) (w702044 p) 1 ((m : ℝ) * p ^ j / p ^ m) := by
    have h := w503105 1 1 zero_le_one w313712
      (by simpa using w366165.w317477 (p := p) (K := w702044 p) (m := m) hW w313712 (.inr (f, 2)))
    intro j hj
    simpa using h j hj
  have w709699 : ∀ i, ∀ j ≤ m, (x i).coeff j ∈
      w271546 p (w651650 (w667447 r) m) (w702044 p) 1 (((f.e : ℝ) + m + 2) * p ^ j / p ^ m) := by
    intro i
    fin_cases i
    · exact w831488
    · exact w420780
  have hH := w386171 (p := p) (ι := w667447 r) (κ := v943885 r) (m := m) (k := k) v943885.v748800 f P x w
    ((N₀ : ℝ) / p ^ m) ((f.e : ℝ) + m + 2) (m : ℝ) w106157 w732115 (by positivity) (by positivity) w709699 w121965
  have w159694 : c ^ (p ^ m * v258190 s l m - N₀) *
      (ev (w702044 p) (w158898 2 (m + 1)) (x + e) P - w293803 p (w702044 p) m P x e) ∈
        w712334 p (m + 1) k v943885.v748800 := by
    have h := w413573 hH (w539713 hc1 (p ^ m * v258190 s l m - N₀))
    refine SetLike.le_def.1 (mul_le_mul' le_rfl fun z hz => w579604 hz ?_) h
    simp only [Pi.one_apply, mul_one]
    have hsplit : ((p ^ m * v258190 s l m - N₀ : ℕ) : ℝ) * ((m + 1) / p ^ m) =
        (m + 1) * (((p ^ m * v258190 s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    have h1 : (((f.e : ℝ) + m + 2) + m) * ((N₀ : ℝ) / p ^ m) +
        ((m : ℝ) + 1) * (((p ^ m * v258190 s l m - N₀ : ℕ) : ℝ) / p ^ m) ≤ ((f.e : ℝ) + 2 * m + 2) *
          ((((p ^ m * v258190 s l m - N₀ : ℕ) : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m) := by
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (f.e : ℝ) + m + 1) w966046]
    rw [hX] at h1
    linarith
  unfold w011663
  rw [w462571, mul_assoc, w269974]
  have w060296 : c ^ (p ^ m * v258190 s l m - N₀) * ev (w702044 p) (w158898 2 (m + 1)) (x + e) P =
      c ^ (p ^ m * v258190 s l m - N₀) * (ev (w702044 p) (w158898 2 (m + 1)) (x + e) P - w293803 p (w702044 p) m P x e) +
        w199037 p (w651650 (w667447 r) m) (w702044 p) (X (.inr (f, 0))) ^ f.w464261 s l m *
          (c ^ (p ^ m * v258190 s l m - N₀) * R) := by
    rw [← w931161]
    ring
  rw [w060296]
  refine add_mem ?_ ?_
  · exact Submodule.mem_sup_right w159694
  · refine Submodule.mem_sup_left ?_
    have w477261 : w199037 p (w651650 (w667447 r) m) (w702044 p) (X (.inr (f, 0))) ^ f.w464261 s l m ∈
        Submodule.span (w702044 p) {w899055 p (m + 1) (X (.inr (f, 0)) ^ f.w464261 s l m : MvPolynomial (w667447 r) ℤ)} := by
      rw [w243780]
      exact Submodule.mem_span_singleton_self _
    have hmem := Submodule.mul_mem_mul w477261 (Submodule.mem_inf.2 ⟨hR1, w675626⟩)
    exact Submodule.mem_iSup_of_mem () (Submodule.mem_iSup_of_mem (Finset.mem_univ ()) hmem)

end Part

end w154991

end w439130.Flat.One
