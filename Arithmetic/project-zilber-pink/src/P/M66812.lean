import P.M56581
import P.M77392
import P.M69940
import P.M45324
import P.M89826

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace w399838.C.w767639
open Matrix MvPolynomial w581521 w581521.w704916 w581521.w704916.P w399838.K w399838.w060607
open w397618 (w534253 w340002)
open M (w594299 v132643 w758404)
section
variable {s : Sc} {j k n R R' : ℕ} {α β σ : Type} [v405338 ℂ α] [v405338 ℂ β] [Fintype σ] {a : α} {u : β} {c c' : ℂ} {z : σ → ℂ}
theorem w504751 (h : w816339 ℂ R a u) (l : R ≤ R') : w816339 ℂ R' a u := fun j => (h j).imp fun _ p => ⟨w172116 p.1 l, p.2⟩
theorem w292513 (l : 1 ≤ R) : w816339 ℂ R a (0 : ℂ) := w272860 (φ := Prod.snd) (fun _ => K.P.w393698 (K := ℂ) (α := α × ℂ) l (Sum.inr ())) rfl ⟨1, one_ne_zero⟩
theorem w230881 {f : σ → β} (h : ∀ i, w816339 ℂ R a (f i)) : w816339 ℂ R a f := fun j => h j.1 j.2
theorem w572892 {γ : Type} [v405338 ℂ γ] {v : γ} (h : w816339 ℂ R a u) (h' : w816339 ℂ R a v) : w816339 ℂ R a (u, v) := fun j => by cases j; exacts [h _, h' _]
theorem w979956 [w219439 s (Fintype.card σ) 0] (i : σ) (l : 9 ≤ k := by omega) : w816339 ℂ (s.v836415 k) z (z i) :=
  w272860 (φ := fun p : (σ → ℂ) × ℂ => p.2 - p.1 i) (v132842 s k) (sub_self _) ⟨z i + 1, by simp⟩
variable (r1 : w758404 s.F)
include r1
theorem v510590 (φ : β → ℂ → ℂ) [h : v921748 ℂ s (fun p : (α × β) × ℂ => φ p.1.2 p.2) j] (hu : w816339 ℂ (s.v836415 k) a u) (e : φ u c = 0) (n : ∃ t, φ u t ≠ 0)
    (l : j ≤ k := by omega) : w816339 ℂ (s.v836415 (k + 1)) a c :=
  have b : v811181 ℂ α + v811181 ℂ β ≤ s.v836415 k := Fintype.card_sum.ge.trans (le_of_add_le_left (Fintype.card_sum.ge.trans (h.up l).c))
  s.v639272 k ▸ r1 α β _ (s.w774495 k) (le_of_add_le_left b) (le_of_add_le_right b) a u c hu (w272860 (h.up l).h e n)
variable [w219439 s (Fintype.card σ) 0] (h : w816339 ℂ (s.v836415 k) z c) (h' : w816339 ℂ (s.v836415 k) z c')
theorem w658492 [w219439 s n 0] {f g : Fin n → ℂ} (h : ∀ i, w816339 ℂ (s.v836415 k) z (f i)) (h' : ∀ i, w816339 ℂ (s.v836415 k) z (g i)) (l : 9 ≤ k := by omega) :
    w816339 ℂ (s.v836415 (k + 1)) z (∑ i, f i * g i) :=
  v510590 r1 (fun u t => t - ∑ i, u.1 i * u.2 i) (w572892 (w230881 h) (w230881 h')) (sub_self _) ⟨∑ i, f i * g i + 1, by simp⟩
theorem w208701 [w219439 s n 0] (a2 : ∀ x, A 2 x ≤ s.F x) {J Y : w427199 n ℂ} (h : ∀ i j, w816339 ℂ (s.v836415 k) z (J i j)) (e : J * Y = 1) (i j)
    (l : 9 ≤ k := by omega) : w816339 ℂ (s.v836415 (k + 2)) z (Y i j) :=
  s.v639272 (k + 1) ▸ r1 _ (w427199 n ℂ) _ (s.w774495 _) (o097893 s _ _) (o097893 s _ _) z J _ (w504751 (fun p => h p.1 p.2.1 p.2.2) s.up) (w504751 (fun _ => ((v783589.w180934
    ((σ → ℂ) × w427199 n ℂ) (w427199 n ℂ) _ (s.w774495 k) (o097893 s _ _) (o097893 s _ _) (fun _ p => p.1.2 * p.2 = 1) (w946645 s k) () (z, J) Y e).2 (Set.Subsingleton.countable
      fun _ p _ q => (inv_eq_right_inv p).symm.trans (inv_eq_right_inv q))).1 (i, j, ())) ((a2 _).trans_eq (s.v639272 k).symm))
theorem w993930 [w219439 s n 0] (n0 : 0 < n) (h : w816339 ℂ (s.v836415 k) z (c ^ n)) (l : 9 ≤ k := by omega) : w816339 ℂ (s.v836415 (k + 1)) z c :=
  v510590 r1 (fun u t => t ^ n - u) h (sub_self _) ((eq_or_ne c 0).elim (fun e => ⟨1, by simp [e, n0.ne']⟩) fun e => ⟨0, by simp [e, n0.ne']⟩)
include h h'
theorem w489208 (l : 9 ≤ k := by omega) : w816339 ℂ (s.v836415 (k + 1)) z (c * c') :=
  v510590 r1 (fun (u : ℂ × ℂ) t => t - u.1 * u.2) (w572892 h h') (sub_self _) ⟨c * c' + 1, by simp⟩
theorem w361102 (l : 9 ≤ k := by omega) : w816339 ℂ (s.v836415 (k + 1)) z (c / c') := by
  rcases eq_or_ne c' 0 with rfl | e
  · rw [div_zero]; exact w292513 (K.P.v224196 (s.w774495 _))
  exact v510590 r1 (fun (u : ℂ × ℂ) t => t * u.2 - u.1) (w572892 h h') (by simp [e]) ⟨(c + 1) / c', by simp [e]⟩
end
theorem w417255 {D : w063846} {K : w240050.w151962 D} {μ : w018474 K} {n : ℕ} (c c' : w704916.v405338 μ n) {B : Type} [CommRing B] (ψ : B →+* μ.M) (d : Fin n → B → B)
    (hd : ∀ i f, ψ (d i f) = c.δ i (ψ f)) {J Y : w427199 n B} (w513829 : ∀ b i, ψ (J b i) = c.δ i (c'.t b)) (hY : ∀ i j, ψ (Y i j) = c'.δ j (c.t i))
    (Q : ℕ → B → Prop) (q0 : ∀ k, Q k 0) (w087246 : ∀ b i, Q 0 (J b i))
    (w105579 : ∀ k f, Q k f → Q (k + 1) f ∧ ∀ j, Q (k + 1) (∑ i, Y i j * d i f) ∧ ∀ i, Q (k + 1) (Y i j * f)) (l : ℕ) (u : Fin l → Option (Fin n)) (b) :
    ∃ κ : (Fin l → Option (Fin n)) × Fin n → B, (∀ v, Q l (κ v)) ∧
      c'.row (List.ofFn u).reduceOption b = ∑ v, ψ (κ v) • c.row (List.ofFn v.1).reduceOption v.2 := by
  induction l with
  | zero => exact ⟨fun v => J b v.2, fun _ => w087246 _ _, by
      rw [Fintype.sum_prod_type, Fintype.sum_unique]; simp only [List.ofFn_zero, w513829]; exact w263722 b⟩
  | succ l ih =>
    obtain ⟨κ, a, e⟩ := ih fun i => u i.succ
    have S : ∀ G : (Fin (l + 1) → Option (Fin n)) × Fin n → w295602 D.n μ.M, ∑ v, G v =
        ∑ v : (Fin l → Option (Fin n)) × Fin n, (G (Fin.cons none v.1, v.2) + ∑ i, G (Fin.cons (some i) v.1, v.2)) := fun G => by
      rw [Fintype.sum_prod_type, ← (Fin.consEquiv fun _ => Option (Fin n)).sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => Fintype.sum_option _)
    rw [List.ofFn_succ]
    cases u 0 with
    | none => exact ⟨fun v => (v.1 0).elim (κ (Fin.tail v.1, v.2)) fun _ => 0, fun v => by
        beta_reduce; cases v.1 0; exacts [(w105579 _ _ (a _)).1, q0 _], by rw [S]; simpa [List.ofFn_succ] using e⟩
    | some j =>
      refine ⟨fun v => (v.1 0).elim (∑ i, Y i j * d i (κ (Fin.tail v.1, v.2))) fun i => Y i j * κ (Fin.tail v.1, v.2), fun v => by
        beta_reduce; cases v.1 0; exacts [((w105579 _ _ (a _)).2 j).1, ((w105579 _ _ (a _)).2 j).2 _], funext fun p => ?_⟩
      rw [S, List.reduceOption_cons_of_some, show c'.row (j :: _) b p = c'.δ j (c'.row _ b p) from rfl, w303268 c c', e]
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Derivation.leibniz, Finset.mul_sum,
        Finset.sum_mul, Fin.cons_zero, Fin.tail_cons, Option.elim, List.ofFn_succ, Fin.cons_succ, List.reduceOption_cons_of_none,
        List.reduceOption_cons_of_some, hd, hY, ← Finset.sum_add_distrib]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_)
      change _ = _ + _ * c.δ i (c.row _ _ p)
      ring
variable {T : w534253} {m : T.w558391} {R R' : ℕ} {ξ x : T.X} {ε : T.F →+* ℂ}
theorem w249396 (h : v132643 m R) (l : R ≤ R') : v132643 m R' :=
  ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, K.P.w377051 h.2.2.2.2.2 l⟩
theorem w657114 {f} (h : M.v785579 m R f) (l : R ≤ R') : M.v785579 m R' f :=
  h.imp fun _ k => ⟨k.1, k.2.1.trans l, fun i => (k.2.2.1 i).imp fun _ p => ⟨w172116 p.1 l, p.2⟩, k.2.2.2⟩
theorem w194487 (h : w997872 ξ ε) : ∃ e : T.Ω →+* ℂ, (∀ f, e (T.ι f) = T.ev ξ f) ∧ ∀ f, e (T.φ f) = ε f :=
  have k := IsFractionRing.lift_algebraMap (K := T.Ω) (g := (T.ev ξ).toRingHom) h.1
  ⟨_, k, fun f => let ⟨_, A, _, B, _, _, _, n, e1, e2⟩ := h.2 f
    mul_right_cancel₀ n (((congrArg _ (k B).symm).trans ((map_mul _ _ _).symm.trans ((congrArg _ e1).trans (k A)))).trans e2.symm)⟩
theorem lead {e : T.Ω →+* ℂ} (he : ∀ f, e (T.ι f) = T.ev ξ f) {ω : T.Ω} (h : w816339 ℂ R (w594299 m ξ) (e ω)) :
    ∃ P : MvPolynomial m.κ w340002, v071449 R P ∧ aeval m.z P ≠ 0 ∧ ∃ u, ω * T.ι (aeval m.z P) = T.ι u := by
  obtain ⟨P, hP, e0, t, n⟩ := h ()
  obtain ⟨P, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap w340002 ℂ) (x := P)).2 fun c h => (mem_coeffs_iff.1 h).elim fun α k =>
    ⟨⟨_, mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ((hP.2 α).imp fun _ p => ⟨p.1, p.2.2.2⟩))⟩, k.2.symm⟩
  obtain ⟨p, -, p2, w042049⟩ := K.R.opt P
  have w501216 : ∀ t, (p.map (aeval m.z).toRingHom).eval₂ (e.comp T.ι) t = ev (w594299 m ξ, t) (map (algebraMap w340002 ℂ) P) := fun t => by
    rw [Polynomial.eval₂_map, show (e.comp T.ι).comp (aeval m.z).toRingHom = (aeval (w594299 m ξ) : MvPolynomial m.κ w340002 →ₐ[w340002] ℂ).toRingHom from
      RingHom.ext fun G => (he _).trans (comp_aeval_apply _ _ G)]
    exact (w042049 ℂ _ t).trans <| Eq.trans (congrArg (aeval · P) (funext fun j => by cases j <;> rfl)) (eval_map _ _ _).symm
  generalize hq : p.map (aeval m.z).toRingHom = q at w501216
  have k : aeval m.z (p.coeff q.natDegree) = q.leadingCoeff :=
    (Polynomial.coeff_map (aeval m.z).toRingHom _).symm.trans (congrArg (Polynomial.coeff · q.natDegree) hq)
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul q ω ((map_eq_zero e).1
    ((Polynomial.hom_eval₂ _ _ _ _).trans ((w501216 _).trans e0))))
  exact ⟨_, ⟨(p2 _).1.trans ((Finset.sup_mono (support_map_of_injective P (algebraMap w340002 ℂ).injective).ge).trans hP.1), fun α =>
    ((p2 _).2 α).elim fun α' e => e ▸ K.P.w661304 (algebraMap w340002 ℂ) (coeff_map (algebraMap w340002 ℂ) P α' ▸ hP.2 α')⟩, k.trans_ne
      (Polynomial.leadingCoeff_ne_zero.2 fun z => n (by rw [← w501216, z, Polynomial.eval₂_zero])), u, by rw [k, hu, Algebra.smul_def, mul_comm]⟩

end w399838.C.w767639
