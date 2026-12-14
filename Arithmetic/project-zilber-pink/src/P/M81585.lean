import P.M66812

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace w399838.C.w767639
open Matrix MvPolynomial w581521 w581521.w704916 w581521.w704916.P w399838.K w399838.w060607
open w397618 (w534253 w340002 w057085)
open M (w594299 v132643 w618418 w467740 w758404)
theorem w787532 {s : Sc} {j k : ℕ} {α β γ : Type} [v405338 ℂ α] [v405338 ℂ β] [v405338 ℂ γ] {a : α} {u : β} (r1 : w758404 s.F) (f : β → γ)
    [h : w299855 ℂ s (fun p : (α × β) × ℂ => f p.1.2) j] (hu : w816339 ℂ (s.v836415 k) a u) (l : j + 2 ≤ k := by omega) : w816339 ℂ (s.v836415 (k + 1)) a (f u) := fun x =>
  v510590 r1 (fun u t => t - v405338.e (K := ℂ) (f u) x) (h := v921748.v121055 (i := j) (j := j) (h := v921748.snd (h := v921748.id' (h := ⟨h.p.c⟩))) (h' := ⟨h.p.c, K.P.co h.p.h x⟩))
    hu (sub_self _) ⟨v405338.e (K := ℂ) (f u) x + 1, by simp⟩ (by omega) ()
theorem w210497 {A : Type} [CommRing A] {N n : ℕ} {P : w544874 A N n} (ok : P.v364617) (i : Fin n) (r : w295602 N A) :
    (of fun j => (P.d i ∘ r + r ᵥ* P.Γ i) ᵥ* P.c j) = (of fun j => r ᵥ* P.c j).map (P.d i) + (of fun j => r ᵥ* P.c j) * P.Γ i +
      (P.Γ i)ᵀ * of fun j => r ᵥ* P.c j := Matrix.ext fun j => congrFun <| by
  have a : P.d i ∘ (r ᵥ* P.c j) = (P.d i ∘ r) ᵥ* P.c j + r ᵥ* (P.c j).map (P.d i) := funext fun k => by
    simp [vecMul, dotProduct, Finset.sum_add_distrib, mul_comm, add_comm]
  have b : (P.Γ i)ᵀ j ᵥ* (of fun j => r ᵥ* P.c j) = r ᵥ* v654344 P.c ((P.Γ i)ᵀ j) := funext fun k => by
    simp only [vecMul, dotProduct, v654344, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, of_apply, Finset.mul_sum, mul_left_comm (r _)]
    exact Finset.sum_comm
  change (_ + _) ᵥ* P.c j = P.d i ∘ (r ᵥ* P.c j) + (r ᵥ* P.c j) ᵥ* P.Γ i + (P.Γ i)ᵀ j ᵥ* of fun j => r ᵥ* P.c j
  rw [a, b, add_vecMul, vecMul_vecMul, vecMul_vecMul, eq_add_of_sub_eq (ok.w107538 i j), vecMul_add, vecMul_add]
  abel
theorem w378981 {n : ℕ} : ∀ w : List (Fin n), w.length ≤ 3 → ∃ u, ∀ b, v489123 (u, b) = w := fun
  | [], _ => ⟨![none, none, none], fun _ => rfl⟩
  | [i], _ => ⟨![some i, none, none], fun _ => rfl⟩
  | [i, j], _ => ⟨![some i, some j, none], fun _ => rfl⟩
  | [i, j, k], _ => ⟨![some i, some j, some k], fun _ => rfl⟩
variable {F : ℕ → ℕ} {T : w534253} {m : T.w558391} {R n N : ℕ} {ξ : T.X} {ε : T.F →+* ℂ}
theorem w069665 (m0 : v132643 m R) {f} (h : w467740 m R f) (x) : w816339 ℂ (A 1 R) (w594299 m x) (T.ev x f) := by
  classical
  obtain ⟨P, p, rfl⟩ := h
  exact w621070 m0.1 m0.2.1 (P := map (algebraMap w340002 ℂ) P) (Q := C ((1 : ℤ) : ℂ)) ⟨(Finset.sup_mono (support_map_subset _ _)).trans p.1, fun α => by
    rw [coeff_map]; exact K.P.w174985 _ (p.2 α)⟩ (w907492 (w511838 (Int.ofNat_le.2 (K.P.v224196 m0.1 (k := 1))) (K.P.v224196 m0.1))) (by simp)
      (by rw [eval_C, Int.cast_one, mul_one, eval_map, comp_aeval_apply]; rfl)

theorem v440542 (g : w265480 F) (r1 : w758404 F) (en : M.w530540 F) (w293067 : w176375 F) (w374330 : w861704 F) (kl : w849801) {D : w063846} {o : w057085 T D} {K : w240050.w151962 D} {μ : w018474 K} {ψ}
    {a₀ a : w688233 m n} {c₀ c : w704916.v405338 μ n} {L : Subring T.F} {P : w544874 L N n} {𝓔 e e' f} {v v' : List (Fin n)}
    {w : Fin N → List (Fin n)} {b : Fin N → Fin n} (ms : w618418 m R) (w265582 : w758121 μ o m ψ) (gp : w997872 ξ ε)
    (h₀ : ∀ b, ψ (a₀.t b) = c₀.t b ∧ ∀ f, ψ (a₀.d b f) = c₀.δ b (ψ f)) (h : ∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f))
    (i₀ : a₀.w231743 ξ) (ia : a.w231743 ξ) (hN : N ≤ R) (ok : P.v364617) (hs : a₀.v753664 P) (re : Real c₀ P (ψ.comp L.subtype) 𝓔)
    (hw : ∀ i, List.length (w i) ≤ 2 ∧ P.w324956 (w i) (b i) = Pi.single i 1) (rj : w816339 ℂ R (w594299 m ξ) (of fun (u : w689164 n) k => ε (P.w324956 (v489123 u) u.2 k)))
    (l : v.length ≤ 3) (l' : v'.length ≤ 3) (hf : ψ f = v376252 c v e v' e') (w628036 : w878349 R m a (fun _ => True) f) :
    w878349 (F^[50] R) m a (w467740 m (F^[50] R)) f := by
  obtain ⟨s, rfl, w980156, a2, a1, w092168⟩ : ∃ s : Sc, s.F = F ∧ (∀ k, R ≤ s.v836415 k) ∧ (∀ x, A 2 x ≤ s.F x) ∧ A 1 R ≤ s.v836415 1 ∧ s.v836415 50 = F^[50] R :=
    ⟨w601798 g ms.1.1, rfl, fun _ => (w601798 g ms.1.1).up (i := 0), w349825 g (n := 1) (by omega), w349825 g (n := 1) (by omega) R, rfl⟩
  obtain ⟨d, d1, Φ, d2, -, d3, w485701⟩ := w628036
  obtain ⟨p, hp⟩ := w378981 v l
  obtain ⟨p', hp'⟩ := w378981 v' l'
  obtain ⟨η, he, hε⟩ := w194487 gp
  obtain ⟨w456038, w475049⟩ := kl D K μ n c₀ N L P _ 𝓔 re
  have := w219439.mk (ms.1.2.1.trans (w980156 0))
  have := w219439.mk (a.hn.trans_le (ms.1.2.2.2.1.trans (w980156 0)))
  have := w219439.mk (hN.trans (w980156 0))
  have := w219439.mk (d1.trans (w980156 0))
  have en := fun k => en T m _ (w249396 ms.1 (w980156 k))
  let φ := ε.comp L.subtype
  have w737277 : ∀ w b, w.length ≤ 3 → ∀ k, w816339 ℂ (s.v836415 k) (w594299 m ξ) fun i => φ (P.w324956 w b i) := fun w b q k => by
    obtain ⟨u, q⟩ := w378981 w q
    rw [← q b]; exact w504751 (fun j => rj ((u, b), j)) (w980156 k)
  have w581416 : ∀ i k, w816339 ℂ (s.v836415 k) (w594299 m ξ) ((P.Γ i).map φ) := fun i k => w230881 fun r => by
    have := w737277 (i :: w r) (b r) (Nat.succ_le_succ (hw r).1) k
    rwa [show P.w324956 (i :: w r) (b r) = P.Γ i r from Eq.trans (congrArg (fun x => P.d i ∘ x + x ᵥ* P.Γ i) (hw r).2) (funext fun j => by
      simp [Pi.single_apply, apply_ite (P.d i)])] at this
  have w627172 : ∀ k i (x : L), w816339 ℂ (s.v836415 k) (w594299 m ξ) (ε x) → w816339 ℂ (s.v836415 (k + 1)) (w594299 m ξ) (ε (P.d i x)) := fun k i x q => by
    rw [(hs i).2, s.v639272]; exact w293067 T m _ (w249396 ms.1 (w980156 k)) ξ ε gp n a₀ i x i₀ q
  have tt : ∀ w b, w816339 ℂ (s.v836415 (2 * List.length w + 26)) (w594299 m ξ) ((of fun j => P.w324956 w b ᵥ* P.c j).map φ) := fun w b => by
    induction w with
    | nil =>
      convert w787532 r1 (fun (q : (Fin n → Fin N → ℂ) × (Fin n → Fin N → ℂ)) => of fun j k => ∑ i, (q.1 i k * q.2 i j - q.1 i j * q.2 i k))
        (w572892 (w230881 fun i => w737277 [] i (by simp) 25) (w230881 fun i => w737277 [i] b (by simp) 25)) using 1
      exact Matrix.ext fun j k => (congrArg φ ((ψ.injective.comp Subtype.val_injective) (w475049 b j k))).trans (by
        simp only [map_sum, map_sub, map_mul]; rfl)
    | cons i w ih =>
      rw [show P.w324956 (i :: w) b = P.d i ∘ P.w324956 w b + P.w324956 w b ᵥ* P.Γ i from rfl, w210497 ok]
      generalize (of fun j => P.w324956 w b ᵥ* P.c j) = t at ih ⊢
      have u : w816339 ℂ (s.v836415 (2 * w.length + 26 + 1)) (w594299 m ξ) ((t.map (P.d i)).map φ) := fun p => w627172 _ i (t p.1 p.2.1) (fun _ => ih p) ()
      rw [Matrix.map_add _ (map_add φ), Matrix.map_add _ (map_add φ), Matrix.map_mul, Matrix.map_mul, transpose_map]
      have := w787532 r1 (fun q : w427199 N ℂ × w427199 N ℂ × w427199 N ℂ => q.1 + q.2.1 * q.2.2 + q.2.2ᵀ * q.2.1) (w572892 u (w572892 (w504751 ih s.up) (w581416 i _)))
      dsimp only at this
      exact w504751 this (s.up (by rw [List.length_cons]; omega))
  have w525304 : w816339 ℂ (s.v836415 30) (w594299 m ξ) fun j => (P.c j).map φ := w230881 fun j => w230881 fun i => by
    have := w504751 (tt (w i) (b i)) (s.up (j := 30) (by have := (hw i).1; omega))
    simp only [(hw i).2, single_one_vecMul] at this
    exact fun k => this (j, k)
  obtain ⟨Y, w223984, y2⟩ : ∃ Y : w427199 N T.F, (of fun i j => ((P.c i * P.c j).trace : T.F)) * Y = 1 ∧ 𝓔 * (w825663 D.L μ.M)⁻¹ * 𝓔ᵀ = Y.map ψ := by
    have u := mul_nonsing_inv (of fun i j => ((P.c i * P.c j).trace : T.F)) (Ne.isUnit fun z => (isUnit_det_of_left_inverse w456038).ne_zero
      (((congrArg ψ z).symm.trans (ψ.map_det _)).symm.trans (map_zero ψ)))
    exact ⟨_, u, left_inv_eq_right_inv w456038 ((map_mul ψ.mapMatrix _ _).symm.trans ((congrArg _ u).trans (map_one _)))⟩
  have w393421 : w816339 ℂ (s.v836415 33) (w594299 m ξ) (Y.map ε) := w230881 fun i => w230881 fun j => w208701 r1 a2 (k := 31) (fun i j => by
    convert w787532 r1 (fun q : Fin N → w427199 N ℂ => (q i * q j).trace) w525304 using 1
    exact (AddMonoidHom.map_trace φ _).trans (congrArg _ Matrix.map_mul)) ((map_mul ε.mapMatrix _ _).symm.trans ((congrArg _ w223984).trans (map_one _))) i j
  have w087246 : w933418.v083616 (o.mat 1) = 1 := (congrArg _ (map_one _)).trans (map_one (Rat.castHom ℂ).mapMatrix)
  obtain ⟨κ, t1, -, t2⟩ := w374330 T m _ (w249396 ms.1 (w980156 10)) ξ ε gp D o K μ ψ n a₀ a c₀ c 1 .refl w265582
    (fun b => ⟨(h₀ b).1, (h b).1, fun f => ⟨(h₀ b).2 f, (h b).2 f⟩⟩) (fun x => ⟨fun y => by rw [w087246, one_mulVec]; rfl, fun y _ => by
      rw [map_one, w581521.L.w261683, one_mulVec]; exact ⟨Iff.rfl, fun _ => rfl⟩⟩)
    (fun j => by rw [inv_one, map_one]; exact s.v639272 9 ▸ (en 9 _).1 ξ gp.1 (w979956 j)) i₀ ia
  obtain ⟨X, hX⟩ : ∃ X, X = of κ * of fun (u : w689164 n) k => (P.w324956 (v489123 u) u.2 k : T.F) := ⟨_, rfl⟩
  have w823203 : ∀ u, c.row (v489123 u) u.2 = (X.map ψ * 𝓔) u := fun u => by
    have := t2 u
    rw [w087246, Matrix.map_one _ (map_zero _) (map_one _), vecMul_one] at this
    rw [hX, Matrix.map_mul, Matrix.mul_assoc]
    exact this.trans (funext fun k => (Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun u _ => congrArg _ (congrFun (w474364 re _ _) k).symm))
  have w748634 : f = (X * Y * Xᵀ) (p, e) (p', e') := ψ.injective (by
    rw [hf, v376252, ← hp e, ← hp' e', w823203 (p, e), w823203 (p', e'), dotProduct_mulVec]
    refine congrFun₂ (show X.map ψ * 𝓔 * (w825663 D.L μ.M)⁻¹ * (X.map ψ * 𝓔)ᵀ = (X * Y * Xᵀ).map ψ from ?_) (p, e) (p', e')
    simp only [Matrix.map_mul, transpose_map, ← y2, transpose_mul, Matrix.mul_assoc])
  have w874698 : w816339 ℂ (s.v836415 34) (w594299 m ξ) (ε f) := by
    convert w787532 r1 (fun q : Matrix (w689164 n) (w689164 n) ℂ × Matrix (w689164 n) (Fin N) ℂ × w427199 N ℂ => (q.1 * q.2.1 * q.2.2 * (q.1 * q.2.1)ᵀ) (p, e) (p', e'))
      (w572892 (u := (of κ).map ε) (w504751 t1 ((s.v639272 10).ge.trans s.up)) (w572892 (w504751 rj (w980156 33)) w393421)) using 1
    refine (congrArg ε w748634).trans (congrFun₂ (show (X * Y * Xᵀ).map ε = _ from ?_) _ _)
    simp only [hX, Matrix.map_mul, transpose_map]; rfl
  have w673434 : w816339 ℂ (s.v836415 35) (w594299 m ξ) (T.ev ξ Φ) := by
    rw [← he, ← w485701, map_mul η, map_pow η, he, hε, map_mul (T.ev ξ)]
    have := w787532 r1 (fun q : ℂ × ℂ × ℂ => q.1 * (q.2.1 * q.2.2) ^ d) (w572892 w874698 (w572892 (w979956 (z := w594299 m ξ) (a.I 0))
      (w504751 (w069665 ms.1 (ms.2 a.I) ξ) (a1.trans s.up))))
    exact this
  have := w219439.mk (ms.1.2.2.2.1.trans (w980156 0))
  have := w219439.mk (ms.1.2.2.2.2.1.trans (w980156 0))
  exact ⟨d, d1.trans ((w980156 50).trans_eq w092168), Φ, d2, (((en 36 Φ).2 (s.v639272 35 ▸ (en 35 Φ).1 ξ gp.1 w673434)).2.2.1 _ (o097893 s _ _) d3 d2).imp fun _ q =>
    ⟨w172116 q.1 ((s.v639272 36).ge.trans (s.up.trans_eq w092168)), q.2⟩, d3, w485701⟩

end w399838.C.w767639
