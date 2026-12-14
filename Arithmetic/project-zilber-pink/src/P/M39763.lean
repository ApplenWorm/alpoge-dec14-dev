import P.M09322

set_option autoImplicit false
noncomputable section
namespace w581521.w632733.H.X
open MvPolynomial W V K
open w703024 (w048350)
open w810138.F (w340002)

abbrev w806956 {e : ℕ} (B : ℝ) (k : ℕ) (a : ℂ) (t : Fin e → ℂ) : Prop :=
  v441415 (Set.univ : Set Unit) B k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
abbrev w779882 {e : ℕ} (k : ℕ) (a : ℂ) (t : Fin e → ℂ) : Prop :=
  Int (Set.univ : Set Unit) w340002 k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
def w263970 (e : ℕ) (c : ℝ) : Prop := ∀ (t : Fin e → ℂ) (k : ℕ) (B : ℝ) (a : ℂ), AlgebraicIndependent ℚ t → w779882 k a t →
  (∀ O, w926680.w043453 t O → a ∈ O) → w953472 t 2 (Real.exp B) a → w806956 (B + c * k) k a t
def w879198 (c : ℕ) : Prop := ∀ (κ : Type) (t : κ → ℂ) (x : Fin 2 → ℂ) Q f, (∀ i, w816339 Q t (x i)) → w816339 Q x f → w816339 ((Q + 2) ^ c) t f
variable {c₃ w319233 r r' Q Q' Q₂ w w' ν μ : ℕ} {B a₁ a₂ c₄ : ℝ} {d d' : ℂ}
theorem v537254 {e e' m m' : ℕ} (h : e' = e) (pt : w806778 e c₃) (cl : w263970 e c₄) (rk : w879198 w319233) {t : Fin e' → ℂ} {x : Fin e → ℂ} {δ} {b : Fin r → ℂ}
    {F : Subfield ℂ} {E : IntermediateField F ℂ} {q} {u G G' K A : ℂ} (du : Dual t δ) (hF : F = v457408 t ⊔ .closure (.range b))
    (hb : ∀ i, w816339 Q t (b i)) (fd : FiniteDimensional F E) (ga : IsGalois F E) (w269440 : Module.finrank F E ∣ ν)
    (hx : ∀ j, x j ∈ E ∧ w337609 x (q j) ≠ 0 ∧ (q j).totalDegree ≤ Q ∧ ∀ i, j < i → (q j).degreeOf i = 0) (hu : u ∈ E)
    (w553964 : w435135 q x B w (d * (u / G))) (d0 : d ≠ 0 ∧ w134706 B d) (w761428 : d' ≠ 0 ∧ w134706 B d') (w327731 : w806956 B m (d * G) x) (w002626 : w806956 B m' (d' * G') t)
    (K0 : K ≠ 0) (hK : K = ((Matrix.of fun i j => δ i (x (Fin.cast h j))).det ^ w / G) ^ w' * G' ^ w) (w828684 : 0 < Q₂)
    (r1 : ∀ j y, y = K * (Fin.cons 1 x : Fin (e + 1) → ℂ) j → IsIntegral (v457408 t) y → w816339 Q₂ t y)
    (hμ : μ = (ν * Q.factorial ^ (r + 1)) ^ (e * w)) (x1 : w161148 a₁ μ) (w838305 : w161148 a₂ ((Q + (Q₂ + 2) ^ w319233 + 2) ^ (c₃ * w)))
    (hA : A = (μ * d) ^ w' * d' ^ w * (K * u ^ w')) (r2 : IsIntegral (v457408 t) A → w779882 w A t) :
    w806956 (w' * (a₁ + (B + a₂)) + w * B + c₄ * w) w A t := by
  subst h
  replace hK : K = ((Matrix.of fun i j => δ i (x j)).det ^ w / G) ^ w' * G' ^ w := hK
  have w014643 := fun j => w791408 (w413391 (t := t) j)
  have FS : F ≤ w201609 t := hF ▸ sup_le w791408 (Subfield.closure_le.2 (Set.range_subset_iff.2 fun i =>
    let ⟨_, a, _, c, z⟩ := hb i; w688870 a (fun m => (c m).2) w014643 z))
  have w334846 : ∀ y ∈ E, y ∈ w201609 t := fun y k => w100799 FS ((IsIntegral.of_finite F (⟨y, k⟩ : E)).map E.val)
  have w394176 := fun j => w334846 _ (hx j).1
  have w750049 : (Matrix.of fun i j => δ i (x j)).det ∈ w201609 t := by
    rw [Matrix.det_apply']
    exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ =>
      w673711.w006465 _ (fun a k => ⟨w791408 k, w791408 (w673711.w338135 du _ a k)⟩) (w394176 j) (w183701.1 (w394176 j)))
  have w305071 : K ∈ w201609 t := hK ▸ mul_mem (pow_mem (div_mem (pow_mem w750049 _)
    (w144627 w327731 (Set.mem_univ ()) d0 (Fin.cases (one_mem _) w394176))) _) (pow_mem (w144627 w002626 (Set.mem_univ ()) w761428 (Fin.cases (one_mem _) w014643)) _)
  obtain ⟨p1, p2⟩ := pt r Q _ w ν B t x δ b F E q _ du hF hb fd ga w269440 (fun j => ⟨(hx j).1, rk _ t ![K * x j, K] Q₂ _ (Fin.forall_fin_two.2
    ⟨r1 j.succ _ rfl (w183701.1 (mul_mem w305071 (w394176 j))), r1 0 _ (mul_one K).symm (w183701.1 w305071)⟩) (w621070 0 1 K0 (by simp) w828684), (hx j).2⟩) w553964
  have i := r2 (w183701.1 (hA ▸ mul_mem (mul_mem (pow_mem (mul_mem (natCast_mem _ _) (w892407 (w277309 d0.2.1))) _) (pow_mem (w892407 (w277309 w761428.2.1)) _))
    (mul_mem w305071 (pow_mem (w334846 _ hu) _))))
  rw [← hμ] at p1
  have eA : A = (μ * (d * (u / G) * (Matrix.of fun i j => δ i (x j)).det ^ w)) ^ w' * (d' * G') ^ w := by rw [hA, hK]; ring
  obtain ⟨l1, w079641⟩ := w954638 w002626 (Set.mem_univ ())
  have w269608 : ∀ O, w926680.w043453 t O → ∀ j, 1 * t j ∈ O := fun O o j => by
    simpa using (w673711.v413562 o (X j) 1).2 fun μ => by rw [coeff_X]; split_ifs <;> simp
  generalize d * (u / G) * (Matrix.of fun i j => δ i (x j)).det ^ w = g at *
  refine cl t w _ A ((w004738.v777704 du).restrictScalars (algebraMap ℚ w340002).injective) i (fun O o => eA ▸ mul_mem (pow_mem (p1 O o) _)
    (pow_mem (by simpa using l1 O 1 (Fin.cases (by simp) (w269608 O o))) _)) fun σ => (p2 σ).imp fun S => And.imp_right fun k φ a b c => ?_
  have w456038 : ‖φ g‖ ≤ Real.exp (B + a₂) := (k φ a b c).trans (by
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast w838305.2) (Real.exp_pos _).le)
  have w475049 : ‖φ (d' * G')‖ ≤ Real.exp B := (w079641 φ).trans (mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ (norm_nonneg _)
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 (Fin.cases (by simp) fun j => (norm_le_pi_norm (φ ∘ t) j).trans b))))
  have w303567 := x1.2
  rw [eA, map_mul, map_pow, map_pow, map_mul φ (μ : ℂ), map_natCast, norm_mul, norm_pow, norm_pow, norm_mul, Complex.norm_natCast, Real.exp_add,
    Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_add]
  gcongr

theorem w973423 {A : Type} {Y : Set A} {e k : ℕ} {G : A → ℂ} {s : A → Fin (e + 1) → ℂ} {y} (h : v441415 Y B k (fun y => d * G y) s) (m : y ∈ Y)
    (n : s y 0 ≠ 0) : w806956 B k (d * (G y / s y 0 ^ k)) (w975834 (s y)) :=
  w581077 h m (s y 0)⁻¹ (by ring) fun j => (w974951 n j).trans (div_eq_inv_mul _ _)
theorem w326945 {e e' k : ℕ} (h : e' = e) (pt : w806778 e c₃) (cl : w263970 e c₄) (rk : w879198 w319233) {z : Fin r → ℂ} {z' : Fin r' → ℂ}
    {A : Fin (e + 1) → Fin r → ℂ} {A' : Fin (e' + 1) → Fin r' → ℂ} {s s'} (a : ∀ j i, A j i ∈ w340002) (a' : ∀ j i, A' j i ∈ w340002)
    (u : ∀ j, s j = ∑ i, A j i * z i) (u' : ∀ j, s' j = ∑ i, A' j i * z' i) (s0 : s 0 ≠ 0) (w906271 : s' 0 ≠ 0) {J W W' l l' : ℂ}
    (ξ : Fin e' → Derivation ℚ ℂ ℂ) (w847787 : J ≠ 0) (w586492 : l * W ^ w ≠ 0) (w606692 : l' * W' ^ (k + 1) ≠ 0)
    (v : v489123 (fun j => s (j.cast (congrArg (· + 1) h))) (fun j a => ξ a (s (j.cast (congrArg (· + 1) h)))) = J * W)
    (v' : v489123 s' (fun j a => ξ a (s' j)) = W') (co : ∃ E : IntermediateField (v099498 z') ℂ, FiniteDimensional (v099498 z') E ∧ IsGalois (v099498 z') E ∧
      Module.finrank (v099498 z') E ∣ ν ∧ v099498 z ≤ E.toSubfield) (hb : ∀ i, w816339 Q' (w975834 s') (z' i / s' 0)) {q} (q0 : ∀ j, w337609 (w975834 s) (q j) ≠ 0)
    (w881442 : ∀ j, (q j).totalDegree ≤ Q ∧ ∀ i, j < i → (q j).degreeOf i = 0) {i}
    (w553964 : w435135 q (w975834 s) B w (d * (z i * s 0 ^ (w * (e + 1)) / (l * W ^ w)))) (d0 : d ≠ 0 ∧ w134706 B d) (w761428 : d' ≠ 0 ∧ w134706 B d')
    (w327731 : w806956 B (w * (e + 1) + 1) (d * (l * W ^ w / s 0 ^ (w * (e + 1) + 1))) (w975834 s))
    (w002626 : w806956 B ((k + 1) * (e' + 1) + 1) (d' * (l' * W' ^ (k + 1) / s' 0 ^ ((k + 1) * (e' + 1) + 1))) (w975834 s')) (w828684 : 0 < Q₂)
    (r1 : ∀ j f, f = l' ^ w / l ^ (k + 1) * ((J ^ w * s 0) ^ k * (J ^ w * s j)) / s' 0 ^ w → IsIntegral (v457408 (w975834 s')) f → w816339 Q₂ (w975834 s') f)
    (hμ : μ = (ν * (Q + Q').factorial ^ (r' + 1)) ^ (e * w)) (x1 : w161148 a₁ μ) (w838305 : w161148 a₂ ((Q + Q' + (Q₂ + 2) ^ w319233 + 2) ^ (c₃ * w))) {f : ℂ}
    (hf : f = (μ * d) ^ (k + 1) * d' ^ w * (l' ^ w / l ^ (k + 1) * (J ^ w * z i) ^ (k + 1)))
    (r2 : IsIntegral (v457408 (w975834 s')) (f / s' 0 ^ w) → w779882 w (f / s' 0 ^ w) (w975834 s')) :
    v441415 (Set.univ : Set Unit) ((k + 1 : ℕ) * (a₁ + (B + a₂)) + w * B + c₄ * w) w (fun _ => f) fun _ => s' := by
  obtain ⟨F, fd, ga, nu, le⟩ := co
  obtain ⟨δ, du, hK⟩ := v757872 (l' := l') (w' := k + 1) h ξ s0 w906271 v v' w586492 (ne_zero_pow k.succ_ne_zero (right_ne_zero_of_mul w606692))
  obtain ⟨a1, a2, -⟩ := w065145 a z u s0
  have w702372 := left_ne_zero_of_mul w586492
  have w796452 := left_ne_zero_of_mul w606692
  rw [show z i * s 0 ^ (w * (e + 1)) / (l * W ^ w) = z i / s 0 / (l * W ^ w / s 0 ^ (w * (e + 1) + 1)) by
    rw [div_div_div_eq, pow_succ', mul_left_comm, mul_div_mul_left _ _ s0]] at w553964
  exact w581077 (v537254 h pt cl rk du (w065145 a' z' u' w906271).2.2 (fun i => w395087 (hb i) (Nat.le_add_left Q' Q)) fd ga nu
    (fun j => ⟨le (a2 j), q0 j, (w881442 j).1.trans (Nat.le_add_right Q Q'), (w881442 j).2⟩) (le (a1 i)) w553964 d0 w761428 w327731 w002626 (by
      simp [w847787, w702372, w796452, s0, w906271]) hK w828684 (fun j f u => r1 j f (by rw [u, w974951 s0]; field_simp; ring)) hμ x1 w838305 (by
      rw [hf, mul_div_assoc, div_mul_eq_mul_div (_ * _), mul_assoc (_ / _), ← mul_pow, mul_assoc (J ^ w), mul_div_cancel₀ _ s0]) r2)
    (Set.mem_univ ()) (s' 0) (mul_div_cancel₀ _ (pow_ne_zero _ w906271)).symm fun j => by rw [w974951 w906271, mul_div_cancel₀ _ w906271]
variable {D D' : w063846} {M M' M'' L Δ : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ} {z' : w295602 D'.n ℝ → Fin r' → ℂ} {β : Fin (v426578 D) → w295602 D.n ℂ}
  {β' : Fin (v426578 D') → w295602 D'.n ℂ} {lam w952561 : ℂ}
theorem w272982 {κ : Type} {a} {s : _ → κ → ℂ} (h : D.w750543 a) (h' : ∀ j, D.w750543 (s · j)) (o : Option κ) : D.w750543 fun x => o.elim (a x) (s x) := by
  cases o
  exacts [h, h' _]
theorem w854739 {κ κ' : Type} {s : _ → κ → ℂ} {s' : _ → κ' → ℂ} (h : ∀ j, D.w750543 (s · j)) (h' : ∀ j, D.w750543 (s' · j)) (o) :
    D.w750543 fun x => Sum.elim (s x) (s' x) o := by
  cases o
  exacts [h _, h' _]
theorem w980892 {cd} (lam : ℂ) (A) (c : w688233 D β cd) (E : v200799 D M w z Δ) (o : Option (Fin r)) :
    D.w750543 fun x => o.elim (lam * v778588 D β (w975141 z A) x ^ w) (z x) :=
  w272982 ((v549765 D).mul_mem ((v549765 D).algebraMap_mem lam) ((v549765 D).pow_mem (c.w630400 fun j => (w549861 E A j).1.1) w)) (fun i => (E.w357546 i).1.1) o
theorem w391534 {s : w295602 D.n ℝ → Fin (v426578 D + 1) → ℂ} {y} {ξ : Fin (v426578 D) → Derivation ℚ ℂ ℂ} (h : ∀ a j, ξ a (s y j) = v592540 D (β a) (s · j) y) :
    v489123 (s y) (fun j a => ξ a (s y j)) = v778588 D β s y := congrArg (v489123 _) (funext₂ fun j a => h a j)
theorem w457090 {cd w576969 A A' q q' π J} (w287158 : w192061) (c : w688233 D β cd) (c' : w688233 D' β' w576969) (E : v200799 D M w z Δ) (E' : v200799 D' M' w' z' Δ)
    (pt : w806778 (v426578 D) c₃) (cl : w263970 (v426578 D) c₄) (rk : w879198 w319233) (l : w384519 D w z (fun y => lam * v778588 D β (w975141 z A) y ^ w) Q B A q d)
    (l' : w384519 D' w' z' (fun y => w952561 * v778588 D' β' (w975141 z' A') y ^ w') Q' B A' q' d') (w269440 : M * L ∣ M'') (w828684 : 0 < Q₂)
    (w022064 : ∀ a y, D'.w387038 M'' (w' * w) a → w245186 D'.X (fun x (o : Option _) => o.elim (a x) (w975141 z' A' x)) y → ∀ f, f = a y / w975141 z' A' y 0 ^ w →
      IsIntegral (v457408 (w975834 (w975141 z' A' y))) f → w816339 Q₂ (w975834 (w975141 z' A' y)) f ∧ w779882 w f (w975834 (w975141 z' A' y)))
    (hμ : μ = (ν * (Q + Q').factorial ^ (r' + 1)) ^ (v426578 D * w)) (x1 : w161148 a₁ μ) (w838305 : w161148 a₂ ((Q + Q' + (Q₂ + 2) ^ w319233 + 2) ^ (c₃ * w)))
    (T : w062698 D D' β β' π J L) (co : w129986 D'.X (fun y => z (π y)) z' ν) (i : Fin r) :
    v441415 D'.X (w' * (a₁ + (B + a₂)) + w * B + c₄ * w + w * B) w
      (fun y => (μ * d) ^ w' * d' ^ w * (w952561 ^ w / lam ^ w' * (J y ^ w * z (π y) i) ^ w')) z' := by
  obtain ⟨h, hw⟩ := T.wr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero E'.pos.2.2.2.1.ne'
  have fs := w549861 E A
  have hs' := fun j => (w549861 E' A' j).1.1
  have hG := w980892 lam A c E
  have hG' := w980892 w952561 A' c' E'
  obtain ⟨d0, ⟨-, a, -⟩, w080424, w881442, w553964⟩ := l
  obtain ⟨w761428, ⟨-, a', w398810⟩, w550306, -, w112488⟩ := l'
  have u : ∀ x j, w975141 z A x j = ∑ i, A j i * z x i := fun _ _ => rfl
  have u' : ∀ x j, w975141 z' A' x j = ∑ i, A' j i * z' x i := fun _ _ => rfl
  generalize w975141 z A = s at *
  generalize w975141 z' A' = s' at *
  have hs := w854739 (s := fun x => s (π x)) (fun j => T.w499379.2.2 _ (fs j).1.1) hs'
  have w085608 := w793679 ((μ * d) ^ (k + 1) * d' ^ w) (w793679 (w952561 ^ w / lam ^ (k + 1)) (w638585 (w414554 (T.w357546 _ _ _ (E.w357546 i)) w269440) (k + 1)))
  have f1 := fun j => w414554 (w793679 (w952561 ^ w / lam ^ (k + 1)) (w186267 (w638585 (T.w357546 _ _ _ (fs 0)) k) (T.w357546 _ _ _ (fs j)))) w269440
  rw [← add_one_mul] at f1
  have hp : ∀ p : Fin r × Fin r', D'.w750543 fun x => z (π x) p.1 * z' x p.2 := fun p =>
    (v549765 D').mul_mem (T.w499379.2.2 _ (E.w357546 _).1.1) (E'.w357546 _).1.1
  obtain ⟨y, ⟨v1, v2⟩, ⟨v3, w490815⟩, w269817, v6⟩ := (((w425456 fun o => T.w499379.2.2 _ (hG o)).v873474 (w425456 hG')).v873474
    (((w425456 (w272982 w085608.1.1 hs')).v873474 (w376258 fun j => w272982 (f1 j).1.1 hs')).v873474 ((w425456 hs).v873474 (w425456 hp)))).ex c'
  have m := v2.1
  obtain ⟨w586492, s0, q0, w553964⟩ := w553964 _ (w604047 T.on v1)
  obtain ⟨w606692, w906271, -, w112488⟩ := w112488 _ v2
  choose ξ hξ using w107538 w287158 c' hs w269817
  have w747348 := (w391534 (s := fun x j => s (π x) (j.cast (congrArg (· + 1) h))) fun a j => hξ a (.inl _)).trans
    (hw s (fun j => (fs j).1.1) y m)
  have w583709 := w391534 (s := s') fun a j => hξ a (.inr j)
  have w462446 := w973423 w080424 (T.on.1 m) s0
  have w810668 := w973423 w550306 m w906271
  have w623347 := fun j f u v => (w022064 _ y (f1 j) (w490815 j) f u v).1
  have w355749 := fun v => (w022064 _ y w085608 v3 _ rfl v).2
  have := w326945 h pt cl rk a a' (u (π y)) (u' y) s0 w906271 ξ (T.w499379.1 y m) w586492 w606692 w747348 w583709 (co.2 y m (w148920 v6)) (fun i => (w112488 i).1) q0 w881442
    (w553964 i).2 ⟨d0.1, d0.2.1⟩ ⟨w761428.1, w761428.2.1⟩ w462446 w810668 w828684 w623347 hμ x1 w838305 rfl w355749
  simpa only [mul_one] using (w703024.w255593 _ _ _ _ _ B _ 1 _ _ z' one_pos (w735266 v3 this)).1 w398810
def w747348 (e : ℕ) (Y : ℝ) : ℝ := e * Y * (Y + (Y + 1) * ((Y + Y) * (Y + Y)))
def w583709 (c₂ c₃ w319233 : ℕ) (Y : ℝ) : ℝ := c₃ * Y * (Y + Y + w319233 * (c₂ * (Y + (Y + (Y + Y)) + 1 + Y + 1 + 2 + 1) + 2 + 1) + 1 + 2 + 1)
def w462446 (a₁ a₂ c Y : ℝ) : ℝ := Y * (a₁ + (Y + a₂)) + Y * Y + c * Y + Y * Y
theorem w084376 (h : w156585 D M w z β lam Q B) (l : Q' ≤ Q) : w156585 D M w z β lam Q' B :=
  let ⟨a, b, S, c, d⟩ := h; ⟨a, b, S, ⟨c.1, fun k u => c.2 k (u.trans l)⟩, d⟩
theorem w755921 (w159904 : w363655) (w287158 : w192061) (cl : w926680.w895720) (w522068 : w846414) (pt : ∀ e, ∃ c, w806778 e c) (w384715 : w206699) : w660818 := fun n => by
  choose c₃ pt using pt
  choose c₄ cl using cl
  obtain ⟨w319233, rk⟩ := w650980.w284787 2
  obtain ⟨c₁, w384715⟩ := w384715 n
  obtain ⟨c₂, w022064⟩ := w522068 n
  obtain ⟨c, hc⟩ := w405995 (P := fun e c => c₁ ≤ c ∧ ∀ x : ℝ, x ≥ 0 → |w462446 (w747348 e ((x + 2) ^ c₁ + x)) (w583709 c₂ (c₃ e) w319233 ((x + 2) ^ c₁ + x)) |c₄ e|
      ((x + 2) ^ c₁ + x)| ≤ (x + 2) ^ c) (fun e => (Filter.eventually_ge_atTop c₁).and (show v921748 _ by
    simp only [w747348, w583709, w462446]
    with_reducible_and_instances repeat' first | exact v921748.v011996 | exact v921748.const _ | apply v921748.add | apply v921748.mul | apply v921748.pow)) n
  refine ⟨c, fun D D' r r' M M' w w' z z' Δ β β' lam w952561 B L ν hn hn' hM hM' w858269 w763331 w095620 E E' la la' => ?_⟩
  obtain ⟨h1, h2⟩ := hc (v426578 D) (((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn)
  obtain ⟨Q, A, q, d, l⟩ := w384715 D r M w z Δ hn hM E β lam B w858269 (w084376 la (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨Q', A', q', d', l'⟩ := w384715 D' r' M' w' z' Δ hn' hM' E' β' w952561 B w858269 (w084376 la' (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨cd, k⟩ := ex w159904 la.1
  obtain ⟨w576969, k'⟩ := ex w159904 la'.1
  have p0 : 0 ≤ Real.log (L * ν) := by exact_mod_cast Real.log_natCast_nonneg (L * ν)
  have p1 : ((L * ν : ℕ) : ℝ) = Real.exp (Real.log (L * ν)) := by rw [Real.exp_log (by positivity), Nat.cast_mul]
  generalize Real.log (L * ν) = u at *
  have w109557 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have p2 : (Δ + B + 2) ^ c₁ ≤ (Δ + B + u + 2) ^ c₁ := pow_le_pow_left₀ (by positivity) (by linarith) _
  have w042049 : 0 ≤ (Δ + B + 2) ^ c₁ := by positivity
  replace h2 := (le_abs_self _).trans (h2 (Δ + B + u) (by positivity))
  generalize (Δ + B + 2) ^ c₁ = B₁ at *
  obtain ⟨w223984, y2, w501625⟩ : B₁ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧ Δ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧
    u ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) := ⟨by linarith, by linarith, by linarith⟩
  generalize (Δ + B + u + 2) ^ c₁ + (Δ + B + u) = Y at *
  have w822701 : ∀ {a : ℕ}, a ≤ Δ → (a : ℝ) ≤ Y := fun h => (Nat.cast_le.2 h).trans y2
  have w372155 : w161148 Y (L * ν) := ⟨p0.trans w501625, p1.trans_le (Real.exp_le_exp.2 w501625)⟩
  have w556408 : ((Q + Q' : ℕ) : ℝ) ≤ Y + Y := (Nat.cast_add _ _).trans_le (add_le_add (l.d0.2.2.trans w223984) (l'.d0.2.2.trans w223984))
  have w885804 := w822701 (le_self_add.trans E.pos.2.2.2.2)
  have w319180 := w822701 (le_self_add.trans E'.pos.2.2.2.2)
  have w620099 : ∀ a : ℕ, ((a * w : ℕ) : ℝ) ≤ a * Y := fun a => (Nat.cast_mul _ _).trans_le (mul_le_mul_of_nonneg_left w885804 a.cast_nonneg)
  have x1 : w161148 (w747348 (v426578 D) Y) _ := ((w372155.le (Nat.le_mul_of_pos_left ν w763331)).mul ((w161148.v236714 w556408).pow ((Nat.cast_succ r').trans_le
    (add_le_add_left (w822701 (le_add_self.trans E'.pos.2.2.2.2)) 1)))).pow (w620099 _)
  have w838305 : w161148 (w583709 c₂ (c₃ (v426578 D)) w319233 Y) _ := ((w161148.v376620 w556408).add (((((w161148.v376620 y2).add ((w161148.v376620 (w822701 hM')).mul ((w161148.v376620 (w822701 hM)).mul
    (w372155.le (Nat.le_mul_of_pos_right L w095620))))).add (.v376620 w885804)).v224196.pow le_rfl).v224196.pow le_rfl)).v224196.pow (w620099 _)
  have w617143 := x1.1
  have w020316 := w838305.1
  have w209388 := w372155.1
  have w574720 := abs_nonneg (c₄ (v426578 D))
  refine ⟨_, ?_, w249835.mono (w249835.mul (w249835.pow (w249835.mul x1.v246913 l.d0.2.1) w') (w249835.pow l'.d0.2.1 w)) (.trans ?_ h2), fun π J T co i =>
    w339806 (w457090 w287158 k k' E E' (pt _) (cl _) rk l l' (dvd_mul_left _ M') (Nat.pow_pos (Nat.succ_pos _)) (fun a y f v _ e => e ▸
      (w022064 D' r' M' w' z' Δ hn' hM' E' A' _ w a y l'.lin.1 (Nat.mul_pos E'.pos.2.1 (Nat.mul_pos E.pos.2.1 w763331)) (dvd_mul_right _ _) f v).2.2)
      rfl x1 w838305 T co i) (.trans ?_ h2)⟩
  · exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.pow_pos (Nat.mul_pos w095620 (Nat.pow_pos (Nat.factorial_pos _)))).ne')
      l.d0.1)) (pow_ne_zero _ l'.d0.1)
  · exact (add_le_add (mul_le_mul w319180 (by linarith) (by linarith) w209388) (mul_le_mul w885804 w223984 w042049 w209388)).trans
      ((le_add_of_nonneg_right (mul_nonneg w574720 w209388)).trans (le_add_of_nonneg_right (mul_nonneg w209388 w209388)))
  · exact add_le_add (add_le_add (add_le_add (mul_le_mul w319180 (by linarith) (by linarith) w209388) (mul_le_mul w885804 w223984 w042049 w209388))
      (mul_le_mul (le_abs_self _) w885804 w.cast_nonneg w574720)) (mul_le_mul w885804 w223984 w042049 w209388)

end w581521.w632733.H.X
