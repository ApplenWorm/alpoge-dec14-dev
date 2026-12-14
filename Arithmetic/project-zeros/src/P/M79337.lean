module

public import P.M09698
public import P.M50558
public import P.M30309
public import P.M94218
public import P.M01824

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w581439

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

open w920300.w798474

section w739280

variable {w : w883580.w178017} {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))

private theorem w416338 {sc : w816080} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.w514595 sc (Q i) a) {B : w131897 → w231710 (κ := κ) Q} (hB : w369767 B) {K : ℝ} (hK : 0 < K)
    (hF : w518834 K Q) {b : ℤ} (hb : |b| ≤ 2) {τ' err : ℝ}
    (hτ' : ∀ i : Fin (m + 1), (m + 1) * sc.τ + (2 / K + 2 / Q i) ≤ τ')
    (hP : ∀ E' : w536022 κ m → w131897 → ZMod ((P : ℕ) ^ sc.n),
      (∀ α, w239044 τ' (E' α) (w136914 fun o => v516095 b (B o) α)) →
        dist (w.A.w420401 P (w381257 Finset.univ fun α : w536022 κ m =>
            ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • (J α.2).Y (fun o => v516095 b (B o) α)))
          (w381257 Finset.univ fun α : w536022 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.v439092 P sc.n a (E' α)) ≤ err)
    (E : w536022 κ m → w131897 → ZMod ((P : ℕ) ^ sc.n)) (hE : w098394 sc.τ E (fun α o => ((B o α).val : ℤ))) :
    dist (w.A.w420401 P ((w117314 (κ := κ) J (some b)).Y B))
        ((w.core P).v133105 (w381257 Finset.univ fun k : Fin κ =>
          w497057 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) (some b))) ≤ err ∧
      (w381257 Finset.univ fun k : Fin κ =>
          w497057 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) (some b)).v463997 = 0 := by
  classical
  have w783851 : w369767 fun o α =>
      v516095 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b (fun β => E β o) α :=
    w063112.w523873 hE.1 (Equiv.ofBijective _ (w958524 (κ := κ)
      (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b))
  have w441161 : ∀ α : w536022 κ m, w239044 τ' (fun o => v516095 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b
      (fun β => E β o) α) (w136914 fun o => v516095 b (B o) α) := fun α =>
    ⟨(w834876.1 w783851).1 α, (w973653 hK hF hb hB hE α.1 α.2).trans (hτ' α.2)⟩
  have hd := hP _ w441161
  obtain ⟨𝒦, w716543, hmem, hIn⟩ := w174811 (w := w) h7 (J 0).w321324 w783851
  have w759487 := w491546 h7 (J 0).w321324 b E w783851 w716543 hmem
  have hcone : (w381257 Finset.univ fun α : w536022 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.v439092 P sc.n a
      (fun o => v516095 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b (fun β => E β o) α)) =
      (w.core P).v133105 (w381257 Finset.univ fun α : w536022 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
        w255659 (w.sys P h7) sc.n a
          (fun o => v516095 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b (fun β => E β o) α)) := by
    rw [Core.w544622]
    refine w660159 fun α _ => ?_
    rw [Core.w460046]
    simp only [w178017.v439092, h7, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · rw [w759487, ← hcone]
    exact hd
  · rw [w759487]
    exact w521195.v463997 (hIn _ (w716543.w298875 fun α _ => w716543.smul _ _ (hmem α)))

private theorem w830045 {sc : w816080} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.w514595 sc (Q i) a) {B : w131897 → w231710 (κ := κ) Q} {τ' err : ℝ} (hτ' : sc.τ ≤ τ')
    (hP : ∀ E' : w536022 κ m → w131897 → ZMod ((P : ℕ) ^ sc.n),
      (∀ α, w239044 τ' (E' α) (w136914 fun o => w907778 (B o) α)) →
        dist (w.A.w420401 P (w381257 Finset.univ fun α : w536022 κ m =>
            ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • (J (Fin.rev α.2)).Y (fun o => w907778 (B o) α)))
          (w381257 Finset.univ fun α : w536022 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.v439092 P sc.n a (E' α)) ≤ err)
    (E : w536022 κ m → w131897 → ZMod ((P : ℕ) ^ sc.n)) (hE : w098394 sc.τ E (fun α o => ((B o α).val : ℤ))) :
    dist (w.A.w420401 P ((w117314 (κ := κ) J none).Y B))
        ((w.core P).v133105 (w381257 Finset.univ fun k : Fin κ =>
          w497057 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) none)) ≤ err ∧
      (w381257 Finset.univ fun k : Fin κ =>
          w497057 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) none).v463997 = 0 := by
  classical
  set σ : w536022 κ m ≃ w536022 κ m := Equiv.prodCongr (Equiv.refl (Fin κ)) Fin.revPerm with hσ
  have w783851 : w369767 fun o (α : w536022 κ m) => E (α.1, Fin.rev α.2) o := by
    have h := w063112.w523873 hE.1 (Equiv.arrowCongr σ (Equiv.refl (ZMod ((P : ℕ) ^ sc.n))))
    convert h using 1
    funext o α
    simp [hσ, Equiv.arrowCongr, Fin.revPerm]
    rfl
  have w904687 : ∀ α, w369767 (E α) := fun α => (w834876.1 hE.1).1 α
  have w441161 : ∀ α : w536022 κ m, w239044 τ' (E (α.1, Fin.rev α.2)) (w136914 fun o => w907778 (B o) α) := fun α =>
    ⟨w904687 _, (hE.2 (α.1, Fin.rev α.2)).trans hτ'⟩
  have hd := hP _ w441161
  obtain ⟨𝒦, w716543, hmem, hIn⟩ := w174811 (w := w) h7 (J 0).w321324 w783851
  have w759487 := w895552 h7 (J 0).w321324 E w904687 w716543 hmem
  have hcone : (w381257 Finset.univ fun α : w536022 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.v439092 P sc.n a
      (E (α.1, Fin.rev α.2))) =
      (w.core P).v133105 (w381257 Finset.univ fun α : w536022 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
        w255659 (w.sys P h7) sc.n a (E (α.1, Fin.rev α.2))) := by
    rw [Core.w544622]
    refine w660159 fun α _ => ?_
    rw [Core.w460046]
    simp only [w178017.v439092, h7, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · rw [w759487, ← hcone]
    exact hd
  · rw [w759487]
    exact w521195.v463997 (hIn _ (w716543.w298875 fun α _ => w716543.smul _ _ (hmem α)))

end w739280

private theorem w810841 (sc : w816080) : 1 ≤ sc.Y := by
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.w654244]; norm_num)
  have h1 := (sc.w694196 P₀ hP₀).2
  have h2 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.w899016 P₀ hP₀
  linarith


theorem w047191 : ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], w518834 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.w514595 sc (Q i) a) (B : w131897 → w231710 (κ := κ) Q), w369767 B →
      sc.ω.w953472 (1 / 16) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (E : w536022 κ m → w131897 → ZMod ((P : ℕ) ^ sc.n)),
        w098394 sc.τ E (fun α o => ((B o α).val : ℤ)) → ∀ v : Fin 3,
        dist (w.A.w420401 P ((w117314 (κ := κ) J (v253188 v)).Y B))
            ((w.core P).v133105 (w381257 Finset.univ fun k : Fin κ =>
              w497057 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
                (fun o i => E (k, i) o) (v253188 v))) ≤ w648824.v670591 sc 2 ∧
          (w381257 Finset.univ fun k : Fin κ =>
              w497057 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
                (fun o i => E (k, i) o) (v253188 v)).v463997 = 0 := by
  refine ⟨20, ?_⟩
  intro w sc g w556666 Θ hΘ w731313 κ m hm1 w394628 w263410 Q _ hF _ a J B hB
  classical
  have hT := sc.w487912
  have w743664 := sc.w935568
  have w404670 : 0 < sc.T := by linarith
  have he0 := sc.w126749
  have w904120 : sc.e ≤ (sc.T ^ 20)⁻¹ := w556666.w654594.1.1
  have w665466 : g.β⁻¹ ≤ sc.τ := w556666.w654594.1.2
  have w551961 := sc.w282656
  have w814361 := g.w751549
  have w671688 : Θ ≤ sc.T := (le_self_pow₀ (by linarith : (1 : ℝ) ≤ Θ) (by norm_num : (20 : ℕ) ≠ 0)).trans w731313
  have w459353 : (m : ℝ) ≤ sc.T := w394628.trans w671688
  have w544534 : (κ : ℝ) ≤ sc.T := w263410.trans w671688
  have hcard : (Fintype.card (w536022 κ m) : ℝ) = κ * (m + 1) := by simp [w536022]
  have w336326 : (0 : ℝ) ≤ κ := by positivity
  have hN2 : (Fintype.card (w536022 κ m) : ℝ) ≤ 2 * sc.T ^ 2 := by
    rw [hcard]
    have : (m : ℝ) + 1 ≤ 2 * sc.T := by linarith
    have := mul_le_mul w544534 this (by positivity) w404670.le
    nlinarith
  have w360284 : (Fintype.card (w536022 κ m) : ℝ) + 1 ≤ 3 * sc.G ^ 2 := by
    have : sc.T ^ 2 ≤ sc.G ^ 2 := pow_le_pow_left₀ w404670.le w743664 2
    nlinarith
  have w763151 : (m : ℝ) ≤ sc.G := w459353.trans w743664
  have w787238 : sc.T * (sc.T ^ 20)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact le_self_pow₀ (by linarith) (by norm_num)
  have w049095 : (m : ℝ) * sc.e ≤ 1 :=
    (mul_le_mul w459353 w904120 he0.le w404670.le).trans w787238
  have w220255 := w170960 hT he0.le w904120 w551961.le sc.w840497 w459353
  set τ' : ℝ := (sc.T ^ 40)⁻¹ with w119154
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hττ' : sc.τ ≤ τ' := by nlinarith
  have hτ1 : 2 * τ' ≤ 1 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    have : τ' ≤ 100⁻¹ := by rw [w119154]; exact inv_anti₀ (by norm_num) this
    linarith
  set K : ℝ := (g.β * sc.T) ^ 20 with w423438
  have hK0 : 0 < K := by positivity
  have w703474 : sc.τ ≤ 1 := by linarith
  have w972609 : 1 / K ≤ sc.τ := by
    have h1 : sc.τ⁻¹ ≤ g.β := (inv_le_comm₀ w814361 w551961).1 w665466
    have h2 : 1 ≤ sc.τ⁻¹ := (one_le_inv₀ w551961).2 w703474
    have h3 : g.β ≤ g.β * sc.T := le_mul_of_one_le_right w814361.le (by linarith)
    have h4 : g.β * sc.T ≤ K := le_self_pow₀ (by linarith) (by norm_num)
    rw [one_div]
    exact (inv_le_comm₀ hK0 w551961).2 (by linarith)
  have hY := w810841 sc
  have w165650 : ∀ i, 2 / (Q i : ℝ) ≤ sc.τ / 5 := by
    intro i
    have hQ : (0 : ℝ) < Q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q i))
    have h1 := (J i).hat
    have h2 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ hY
    rw [div_le_div_iff₀ hQ (by norm_num)]
    linarith
  have w478054 : ∀ i : Fin (m + 1), (m + 1) * sc.τ + (2 / K + 2 / Q i) ≤ τ' := by
    intro i
    have a1 : 2 / K ≤ 2 * sc.τ := by
      have : 2 / K = 2 * (1 / K) := by ring
      rw [this]; linarith
    have a2 := w165650 i
    nlinarith
  have hwt : ∀ α : w536022 κ m, (((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) ≤ m := fun α => by
    exact_mod_cast (tsub_le_self : (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0) ≤ m)
  have w327966 : ∀ b : ℤ, ∀ α : w536022 κ m, w369767 fun o => v516095 b (B o) α := fun b α =>
    (w834876.1 (w063112.w523873 hB (Equiv.ofBijective _ (w958524 (κ := κ) (Q := Q) b)))).1 α
  have w978978 : ∀ α : w536022 κ m, w369767 fun o => w907778 (B o) α := fun α =>
    (w834876.1 (w063112.w523873 hB (Equiv.ofBijective _ (w565681 (κ := κ) (Q := Q))))).1 α
  have M0 := w198258 (w := w) hm1 (q := fun α => Q α.2) (fun α => J α.2) (fun α o => v516095 (-1) (B o) α)
    (w327966 (-1)) (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) hwt hττ' hτ1 w360284 w763151 w049095
  have w064955 := w198258 (w := w) hm1 (q := fun α => Q α.2) (fun α => J α.2) (fun α o => v516095 (-2) (B o) α)
    (w327966 (-2)) (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) hwt hττ' hτ1 w360284 w763151 w049095
  have M2 := w198258 (w := w) hm1 (q := fun α => Q (Fin.rev α.2)) (fun α => J (Fin.rev α.2))
    (fun α o => w907778 (B o) α) w978978 (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) hwt hττ' hτ1 w360284 w763151 w049095
  have w800729 : ((Fintype.card (w536022 κ m) : ℝ) + 1) * sc.e ≤ 1 / 48 := by
    have w643135 : (144 : ℝ) ≤ sc.T ^ 18 := by
      have : (100 : ℝ) ^ 18 ≤ sc.T ^ 18 := pow_le_pow_left₀ (by norm_num) hT 18
      have : (144 : ℝ) ≤ 100 ^ 18 := by norm_num
      linarith
    calc ((Fintype.card (w536022 κ m) : ℝ) + 1) * sc.e ≤ (3 * sc.T ^ 2) * (sc.T ^ 20)⁻¹ :=
          mul_le_mul (by nlinarith) w904120 he0.le (by positivity)
      _ = 3 / sc.T ^ 18 := by field_simp
      _ ≤ 1 / 48 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have w532320 : 0 ≤ w001460 (2 * τ') sc.T := Real.sqrt_nonneg _
  have w032394 := w367848 hT he0.le w904120 hN2 hm0 w459353 w532320 (w665871 hT)
  refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω M0 w064955) M2) (by linarith) ?_
  rintro P _ ⟨⟨h0, h1⟩, h2⟩ h7 E hE v
  fin_cases v
  · have h := w416338 (w := w) h7 J hB hK0 hF (b := -1) (by norm_num) w478054 h0 E hE
    exact ⟨h.1.trans w032394, h.2⟩
  · have h := w416338 (w := w) h7 J hB hK0 hF (b := -2) (by norm_num) w478054 h1 E hE
    exact ⟨h.1.trans w032394, h.2⟩
  · have h := w830045 (w := w) h7 J hττ' h2 E hE
    exact ⟨h.1.trans w032394, h.2⟩

end w920300.Filter.w581439
