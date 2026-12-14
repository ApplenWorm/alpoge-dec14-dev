import P.M57127
import P.M00576
import P.M21189
import P.M38800

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w101995
open Matrix w380013 w380013.K w380013.A w380013.w559729 w063846
open w933418 (w940399 v159054 v083616 w846758 w253276 w263970)

theorem v233583 {n l m : ℕ} {H : w692049.w555103 n l} {μ} {A : Type} [CommRing A] (G : w380013.w559729.w161820 H μ A) {Γ c Γ' c' X : w427199 n A} {q r t : A} {u v : Fin m → A}
    {Y : Fin m → w295602 n A} (lw : Fin m → Fin n) (hl : ∀ j, H.wt (lw j) ⬝ᵥ μ < 0) (w076561 : IsUnit (of fun i j => Y i (lw j)).det)
    (h1 : Γ' + Γ * X = ad H.L A (∑ j, u j • Y j) * Γ) (h2 : c' + c * t • X = ad H.L A (∑ j, v j • Y j) * c) (h : q • Γ = r • c)
    (f : w925180 H μ Γ) (f1 : w925180 H μ Γ') (f2 : w925180 H μ c') (un : IsUnit (q • Γ).det) : t • u = v ∧ q • t • Γ' = r • c' := by
  have E : ad H.L A (∑ j, (t • u - v) j • Y j) * q • Γ = q • t • Γ' - r • c' := by
    have : ∑ j, (t • u - v) j • Y j = t • ∑ j, u j • Y j - ∑ j, v j • Y j := by
      simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_assoc]
    rw [this, L.w550753, L.w758509, sub_mul, smul_mul_assoc, mul_smul_comm, ← h1, h, mul_smul_comm, ← h2, smul_add r, ← smul_mul_assoc, ← h]
    simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_comm t q]
    abel
  have F : w925180 H μ (q • t • Γ' - r • c') := fun i j k => by simp [f1 i j k, f2 i j k]
  rw [← E] at F
  have s := G.w743629 (w801746.1 (w304167 (fun i j k => by simp [f i j k]) un.isRegular F))
  have z : t • u - v = 0 := vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 w076561) (Eq.trans (funext fun j => by_contra fun k =>
    (hl j).not_ge (s (lw j) fun z => k ((Finset.sum_apply _ _ _).symm.trans z))) (zero_vecMul _).symm)
  rw [z] at E
  exact ⟨sub_eq_zero.1 z, sub_eq_zero.1 (E.symm.trans (by simp [L.w611040]))⟩
def v219475 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (d : Derivation R A A) : w927134 A :=
  .mk' d.toLinearMap.toAddMonoidHom.toIntLinearMap d.leibniz
theorem v620471 {n l m : ℕ} {H : w692049.w555103 n l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R] (s : A →+* B) (x : R →+* A) (u : Fin m → A)
    (Y : Fin m → w295602 n R) : (ad H.L A (∑ j, u j • fun r => x (Y j r))).map s = ad H.L B (∑ j, s (u j) • fun r => s.comp x (Y j r)) :=
  (w600122 s _).symm.trans (congrArg _ (funext fun r => by simp [Finset.sum_apply]))
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L N k : ℕ} {a a' : w873598 e L}
  {S B A : Type} [CommRing S] [CommRing B] [CommRing A] {𝓗 : Set (w427199 D.n ℚ)} (ι : a.R →+* B) (ι' : a'.R →+* B) {ω : B} {ζ : e.w.V} (c : w427199 e.s.N B)
  (x : a.R →+* S) (x' : a'.R →+* S) (Γ : w427199 e.s.N S)
theorem v687841 {g : w427199 e.s.N A} : w933418.w925180 g ↔ w925180 e.H e.μ g := forall₂_congr fun i j => imp_congr_left (by
  have := e.hH.2.2 i
  have := e.hH.2.2 j
  rw [Fin.lt_def]
  omega)
theorem v113546 (m : a ∈ e.𝒜 L) (h : w590302 p S) (δ : w927134 S) (f) : δ (x f) = ∑ j, δ (x (a.t j)) * x (a.d j f) :=
  have := h.2
  let ⟨_, l⟩ := w990750.w305302 e m
  w568236.w862183.v113546 (w990750.w219399 e m l).w368920 (Ideal.mem_span_singleton_self (p : S)) (δ := δ.toLinearMap.toAddMonoidHom.comp x)
    (fun f g => (congrArg δ (map_mul x f g)).trans (δ.leibniz _ _)) a.dt f
variable (N k) in
def v692636 (s : S →+* A) (β : B →+* A) : Prop := s.comp x = β.comp ι ∧ s.comp x' = β.comp ι' ∧
  (p : A) ^ k • Γ.map s = (p : A) ^ N • c.map β ∧ IsUnit (p : A) ∧ IsUnit (s Γ.det)
variable {ι ι' c x x' Γ}
theorem v791119 (T : w253276 a a' 𝓗 B ι ι' ω ζ k c) (G : w380013.w559729.w161820 e.H e.μ a.R) (m : a ∈ e.𝒜 L) (m' : a' ∈ e.𝒜 L) (h : w590302 p S) (f : w925180 e.H e.μ Γ)
    (g : w559729 a a' x x' Γ) (δ : w927134 S) (i) (t : ∀ j, δ (x (a.t j)) = if i = j then 1 else 0) {s : S →+* A} {β}
    (o : v692636 N k ι ι' c x x' Γ s β) : ∃ (j : ℕ) (d : w927134 B), v692636 N k ι ι' c x x' Γ (v757872 s (p ^ j) δ) (v757872 β 1 d) := by
  obtain ⟨j, d, d1, d2, d3⟩ := T.w107538 i
  obtain ⟨w802905, w538570, w179563, w413218, w225275⟩ := o
  have h1 := congrArg s.mapMatrix (g (.id _) (.id _) δ)
  have h2 := congrArg β.mapMatrix d3
  rw [← e.hH.2.1, w581521.L.w758509] at h2
  simp only [w579524.v157470, t, map_add, map_mul, RingHom.mapMatrix_apply, v620471, v182749, ← w538570] at h1 h2
  simp only [apply_ite s, map_one, map_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, w802905] at h1
  rw [← w600122] at h2
  have w076561 := a'.w076561.map (s.comp x')
  rw [RingHom.map_det] at w076561
  obtain ⟨w456038, w475049⟩ := v233583 (G.map (β.comp ι)) (Y := fun j r => s.comp x' (a'.A j r)) (fun j => (e.s.low j).1) (fun j => by
      have := e.hH.2.2 (e.s.low j).1
      rw [(e.s.low j).2] at this
      simp at this
      omega) w076561 h1 h2 w179563 (w384863 f s) (fun i j l => by simp [f i j l])
    (fun i j l => by simp [v687841.1 T.lie.1 i j l]) (by
      rw [det_smul]
      rw [RingHom.map_det] at w225275
      exact ((w413218.pow _).pow _).mul w225275)
  have w087246 := RingHom.congr_fun w802905
  have w105579 := RingHom.congr_fun w538570
  have w358612 := congrFun w456038
  simp only [RingHom.comp_apply, Pi.smul_apply, smul_eq_mul] at w087246 w105579 w358612
  refine ⟨j, d, RingHom.ext fun r => TrivSqZeroExt.ext ?_ ?_, RingHom.ext fun r => TrivSqZeroExt.ext ?_ ?_,
    Matrix.ext fun u v => TrivSqZeroExt.ext ?_ ?_, TrivSqZeroExt.isUnit_iff_isUnit_fst.2 w413218,
    TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by rwa [w150260])⟩
  · simp [w150260, w087246]
  · simp [w920964, v113546 x m h δ r, t, d1, w087246]
  · simp [w150260, w105579]
  · simp only [RingHom.comp_apply, w920964, v113546 x' m' h δ r, d2 r, map_sum, map_mul, Finset.mul_sum, ← mul_assoc, w105579, w358612, one_mul, mul_comm]
  · simpa [w150260] using congrFun₂ w179563 u v
  · simpa [w150260, w920964] using congrFun₂ w475049 u v
open MvPowerSeries in
theorem w181818 (w644784 : w460388) : w972990 := fun D 𝒞 g _ => (v392561 g.hH.1).imp fun c h => ⟨h.1, by
  rintro p _ e rfl l M w335936 a m a' m' N κ
  have := (e.w369873.phi _ a m).1
  have := a.w619158
  have := v202846 a.w589363
  have := (e.w.V.subtype.comp e.ι).charZero
  by_cases n : ∃ α₀, w929197 (3 * M) (w342685 p α₀) κ
  swap
  · exact ⟨1, one_ne_zero, fun α _ _ _ _ _ _ _ t => (n ⟨α, t.2.1⟩).elim⟩
  obtain ⟨α₀, g⟩ := n
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ := e.w369873.tg M w335936 a m a' m' (2 * N) False α₀
  obtain ⟨P, P0, hP⟩ := v185148 ι (Sum.elim (ι' ∘ a'.t) fun l : _ × _ => c l.1 l.2) (Sum.elim 1 fun _ => p ^ k) (Sum.elim 1 fun _ => p ^ (2 * N))
    (Sum.rec (fun _ => one_ne_zero) fun _ => (a.w589363.pow k).ne_zero)
    (Sum.rec (fun l => (T.alg _ (.inl ⟨l, rfl⟩)).1) fun l => (T.alg _ (.inr ⟨l.1, l.2, rfl⟩)).1)
  refine ⟨P, P0, fun α y x x' Γ ht f fl ⟨t1, t2, E, E', o, o', t⟩ => ?_⟩
  obtain ⟨c', c1, c2⟩ := w632515 (k := k) t
  obtain ⟨z, -, w617143, w020316, rfl⟩ := (T.w715738 _ _ c').2 ⟨α, (v500975 (w708056 w335936) g).2 ⟨t1, t2, False.elim⟩, y, E, E', o, o', c1⟩
  have b : v692636 (2 * N) k ι ι' c x x' Γ (e.w.V.subtype.comp (e.ι.comp constantCoeff)) (e.w.V.subtype.comp z) :=
    ⟨congrArg e.w.V.subtype.comp w617143.symm, congrArg e.w.V.subtype.comp w020316.symm, c2.symm, (Nat.cast_ne_zero.2 v387606.ne_zero).isUnit,
      by rw [RingHom.map_det]; exact w841299 o' t1 t⟩
  have v := @w684590 e.W _ (Fin e.s.m) _ _ (fun u => ∀ (A : Type) [CommRing A] (s : _ →+* A) β, v692636 (2 * N) k ι ι' c x x' Γ s β → s u = 0)
    (fun u h => Subtype.ext (Subtype.ext (h ℂ _ _ b))) fun u i hu A _ s β o => by
    obtain ⟨j, d, o'⟩ := v791119 T ((h.2 p _ v387606 l (w990750.w569586 e.tow681938)).2 _ _ a.w619158 (Ideal.mem_span_singleton_self _)) m m'
      (w442963.v758983 (w644784.2 p e.toLoc).2.1) f fl (v219475 (pderiv i)) i (fun j => by
        obtain ⟨c, h⟩ := ht j
        show pderiv i _ = _
        simp [h, pderiv_X, Pi.single_apply, eq_comm]) o
    exact (o.2.2.2.1.pow j).mul_right_eq_zero.1 ((w920964 s _ (v219475 (pderiv i)) u).symm.trans (congrArg TrivSqZeroExt.snd (hu _ _ _ o')))
  refine ⟨fun i => v fun A _ s β o => ?_, fun i j => v fun A _ s β o => ?_⟩ <;> rw [Polynomial.hom_eval₂, o.1]
  · exact hP (.inl i) A β _ (congrArg _ (RingHom.congr_fun o.2.1 _))
  · exact hP (.inr (i, j)) A β _ (by simpa using congrFun₂ o.2.2.1 i j)⟩

end w581521.w556393.w101995
