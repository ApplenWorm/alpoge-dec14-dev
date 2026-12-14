import P.M80490

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w387038
open w581521 w581521.L Matrix Complex
open w581521.v783488 (v511422)
variable {D : w063846} {N m e e' : ℕ} {s : v568754 N} {ι κ : Type}

theorem w296332.v481252 [Fintype κ] {A : (Fin N → ℂ) → Matrix ι κ ℂ} {x : (Fin N → ℂ) → κ → ℂ} (a : w296332 s m e A) (b : ∀ i, w056596 s m e' (x · i))
    (l : m ≤ 3) (c : Fintype.card κ ≤ s.b) (i : ι) : w056596 s m (e + e' + 2) fun v => (A v *ᵥ x v) i :=
  .v078602 _ l (c.trans (w056596.v983668 _)) fun k => (a i k).mul (b k)
theorem w296332.v130047 {M : Matrix ι κ ℂ} (l : m ≤ 3) (h : ∀ i j, ‖M i j‖ ≤ s.b) : w296332 s m 0 fun _ => M :=
  .const l fun i j => by rw [pow_zero, pow_one]; exact h i j
section
variable (hn : Fintype.card (Fin D.n) ≤ s.b) (hc : ∀ i j k, ‖(D.L.c i j k : ℂ)‖ ≤ s.b) (l : m ≤ 3) {x : (Fin N → ℂ) → w295602 D.n ℂ}
include hn hc l
theorem w442278 (a : ∀ i, w056596 s m e (x · i)) : w296332 s m (e + 2) fun v => ad D.L ℂ (x v) := fun j k =>
  (w056596.v078602 Finset.univ l (hn.trans (w056596.v983668 _)) fun i => (a i).mul (w296332.v130047 (M := (D.L.c i).map Int.cast) l (hc i) j k)).congr
    fun v _ => Matrix.sum_apply _ _ _ _
theorem w697890 (a : ∀ i, w056596 s m e (x · i)) : w296332 s m (3 * e + 14) (fun v => D.e2 (x v)) ∧ w296332 s m (3 * e + 14) fun v => D.e2 (-x v) := by
  have h : ∀ x : (Fin N → ℂ) → w295602 D.n ℂ, (∀ i, w056596 s m (e + 1) (x · i)) → w296332 s m (3 * e + 14) fun v => D.e2 (x v) := fun x a =>
    ((((w296332.v122109 l).add (w442278 hn hc l a)).add (((w442278 hn hc l a).mul (w442278 hn hc l a) l hn).w942729 (c := 2⁻¹) (by norm_num))).mono le_rfl
      (by omega)).congr fun v _ => by rw [w063846.e2, sq]
  exact ⟨h _ fun i => (a i).mono le_rfl e.le_succ, h _ fun i => ((a i).w942729 (c := -1) (by norm_num)).congr fun v _ => (neg_one_mul _).symm⟩
theorem w220399 : w296332 s m 3 (fun _ => w825663 D.L ℂ) ∧ w296332 s m (s.b + 6) fun _ => (w825663 D.L ℂ)⁻¹ := by
  have a : w296332 s m 3 fun _ => w825663 D.L ℂ := fun i j => (w056596.v078602 Finset.univ l (hn.trans (w056596.v983668 _)) fun r =>
    (w296332.v130047 (M := (D.L.c i).map Int.cast) l (hc i)).mul (w296332.v130047 (M := (D.L.c j).map Int.cast) l (hc j)) l hn r r).congr
      fun v _ => by simp [w825663, trace, Matrix.mul_apply]
  refine ⟨a, (((a.v179057 l hn).w942729 (c := (w825663 D.L ℂ).det⁻¹) ?_).mono le_rfl (by omega)).congr fun _ _ => by rw [Matrix.inv_def, Ring.inverse_eq_inv']⟩
  have d : (w825663 D.L ℂ).det = ((w825663 D.L ℤ).det : ℂ) := (Int.cast_det _).symm
  have n := w084195 (R := ℂ) D.mem
  rw [d] at n ⊢
  rw [norm_inv, norm_intCast]
  exact (inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 n))).trans one_le_two
theorem w157682 {σ τ : (Fin N → ℂ) → w988684 D (Fin N)} (a : w296332 s m e σ) (b : w296332 s m e τ) :
    w296332 s m (2 * e + 4) (fun v => R (σ v) (τ v)) ∧ w296332 s m (2 * e + 4) fun v => R' (σ v) (τ v) := by
  have u : w296332 s m (2 * e + 4) fun v => v665522 (σ v) (τ v) := fun i p =>
    ((w442278 hn hc l (x := fun v => (τ v)ᵀ p.1) fun i => b i p.1).v481252 (x := fun v => (σ v)ᵀ p.2) (fun i => a i p.2) l hn i).mono le_rfl
      (by omega)
  exact ⟨((a.w270753 b).mono le_rfl (by omega)).w270753 u, (((b.w942729 (by norm_num)).w270753 (a.w942729 (by norm_num))).mono le_rfl (by omega)).w270753
    fun i p => u i p.swap⟩
end

theorem w305914 (K : w240050.w151962 D) {s : v568754 K.N} {t : Fin K.N → (Fin K.N → ℂ) → ℂ} {ε Ψ : w427199 D.n ℂ} (w388893 : 16 ≤ s.b) (n : D.n ≤ s.b)
    (n' : K.N ≤ s.b) (hc : ∀ i j k, ‖(D.L.c i j k : ℂ)‖ ≤ s.b) (hA : ∀ i p, ‖K.A p i‖ ≤ s.b ∧ ‖K.B i p‖ ≤ s.b)
    (he : ∀ i j, ‖ε i j‖ ≤ s.b ∧ ‖Ψ i j‖ ≤ s.b) (co : ∀ p, w056596 s 3 0 (· p)) (ht : ∀ b, w056596 s 3 2 (t b))
    (hd : w056596 s 3 (4 * s.b) fun v => (v511422 t v).det⁻¹) : w296332 s 2 3 (v511422 t) ∧ w296332 s 0 (300 * s.b) (w123711 K t ε) ∧ w296332 s 0 (300 * s.b) (w487802 K t ε Ψ) ∧
      (∀ r, w296332 s 0 (300 * s.b) fun v => w131897 K t ε Ψ v r) ∧ w296332 s 0 (300 * s.b) fun v => (w123711 K t ε v)ᵀ * w825663 D.L ℂ * w123711 K t ε v := by
  have hn : Fintype.card (Fin D.n) ≤ s.b := (Fintype.card_fin _).trans_le n
  have hN : Fintype.card (Fin K.N) ≤ s.b := (Fintype.card_fin _).trans_le n'
  have l : 1 ≤ 3 := by omega
  have w702372 : 0 ≤ 3 := by omega
  obtain ⟨k, k'⟩ := w220399 hn hc l
  have p : w296332 s 1 (2 * s.b) fun _ => f670928 K := (k'.mul (w296332.v130047 (M := K.Aᵀ) l fun i j => (hA i j).1) l hn).mono le_rfl (by omega)
  have B := w296332.v130047 (M := K.B) l fun i j => (hA i j).2
  have E := w296332.v130047 (M := ε) l fun i j => (he i j).1
  have j : w296332 s 2 3 (v511422 t) := fun b q => (ht b).w107538 q
  have w630743 := j.mono one_le_two le_rfl
  have j' : w296332 s 1 (6 * s.b) fun v => (v511422 t v)⁻¹ := fun a b => (((hd.mono l le_rfl).mul (w630743.v179057 l hN a b)).mono le_rfl
    (by omega)).congr fun v _ => by simp only [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  have c : ∀ q, w056596 s 1 (7 * s.b) fun v => ((2 : ℂ) • w321856 K t v) q := fun q => (((w056596.v078602 Finset.univ l (hN.trans (w056596.v983668 _))
    fun i => j.w107538 j' l n' i i q).w942729 (c := 2) (by norm_num)).mono le_rfl (by omega)).congr
      fun v _ => by rw [Pi.smul_apply, smul_eq_mul, w321856, Finset.sum_apply]
  obtain ⟨h1, h2⟩ := w697890 hn hc l (x := w368920 K t) (p.v481252 c l hN)
  obtain ⟨h3, h4⟩ := w697890 hn hc l (x := fun v => K.B *ᵥ v) (B.v481252 (fun q => (co q).mono l le_rfl) l hN)
  have g : w296332 s 1 (37 * s.b) (w991681 K t) := (h3.mul h1 l hn).mono le_rfl (by omega)
  have g' : w296332 s 1 (37 * s.b) (w948597 K t) := (h2.mul h4 l hn).mono le_rfl (by omega)
  obtain ⟨r, r'⟩ := w157682 hn hc l (e := 44 * s.b) ((g.mul (p.mul w630743.v159054 l hN) l hn).mono le_rfl (by omega))
    ((g.mul (B.mul j' l hN) l hn).mono le_rfl (by omega))
  have G : w296332 s 1 (2 * (44 * s.b) + 4) (w123711 K t ε) := r.w270753 (E.mono le_rfl (by omega))
  have G' : w296332 s 0 (164 * s.b) (w487802 K t ε Ψ) := fun i => i.rec (((r'.v159054.mul k l hn).mul ((g.mul (w296332.v130047 (M := Ψ) l
    fun i j => (he i j).2) l hn).mul g' l hn) l hn).mono zero_le_one (by omega)) (E.mono zero_le_one (by omega))
  exact ⟨j, G.mono zero_le_one (by omega), G'.mono le_rfl (by omega), fun q => (G'.mul (G.w107538 (j'.mono zero_le_one le_rfl) w702372 n' q)
    w702372 hn).mono le_rfl (by omega), ((G.v159054.mul k l hn).mul G l hn).mono zero_le_one (by omega)⟩

end w399838.v999912.w387038
