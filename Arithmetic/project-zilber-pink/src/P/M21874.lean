import P.M33789
import P.M64142

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w837581
open Matrix Complex Filter Topology w581521.w240050.Ab
open w964983 (v930430)
open w964983.P (w893910 w963817)
open v783488.w851393 (w206181)
variable {D : w063846} {K : w151962 D} (H : w947202) (lv : F.w249175) (w899098 : v568754.w950072) (bs : w175482) {k w r N M : ℕ} {x y : w295602 D.n ℝ} {c d : w773707 D}
  {β γ : w473129 D.n} {e : w427199 D.n ℝ} {θ : w295602 D.n ℝ → Fin r → ℂ} {a a' g : w427199 D.n ℚ} {f f' : w585939 D}

theorem w912113 (v : M ∣ N) : D.w499190 N ≤ D.w499190 M :=
  Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 v).trans (h.2 i j)⟩
theorem w135963 (v : M ∣ N) (m : D.w387038 M w f) : D.w387038 N w f := ⟨m.1, fun γ h => m.2 γ (w912113 v h)⟩
theorem w697218 (β γ : w473129 D.n) : w430843 (β * γ) = w430843 β * w430843 γ := L.w283727 β γ
def w661643 (K : w151962 D) (k : ℕ) (θ : w295602 D.n ℝ → Fin r → ℂ) (c : w773707 D) (N : ℕ) (d : w773707 D) : Prop := d.σ = c.σ ∧ K.w031389 d k θ θ ∧
  ∀ w f f', k ∣ w → w879198 D w f → D.w387038 N w f' → K.J c w f f' → K.J d w f f'
def v208099 (K : w151962 D) (k : ℕ) (c : w773707 D) (N : ℕ) (g a : w427199 D.n ℚ) : Prop := w872068 D a ∧
  ∀ w f f', k ∣ w → w879198 D w f → D.w387038 N w f' → K.J c w f f' → K.J c w (v276258 D (w343542 g) w f) (v276258 D (w343542 a) w f')
theorem v208099.le (v : M ∣ N) (h : v208099 K k c N g a) : v208099 K k c M g a := ⟨h.1, fun w f f' p q m => h.2 w f f' p q (w135963 v m)⟩

theorem inj (w140793 : w705121 D e) (q : w872068 D a) (q' : w872068 D a') (h : e.map ofReal * v083616 D a = e.map ofReal * v083616 D a') : a = a' := by
  replace h : e * w343542 a = e * w343542 a' := Matrix.map_injective ofReal_injective
    ((Matrix.map_mul (f := ofRealHom)).trans (h.trans (Matrix.map_mul (f := ofRealHom)).symm))
  refine Matrix.map_injective (Rat.cast_injective (α := ℝ)) (Matrix.ext fun i j => ?_)
  obtain ⟨u, hu⟩ : ∃ u, u = w343542 a *ᵥ w729349 (Pi.single j 1) - w343542 a' *ᵥ w729349 (Pi.single j 1) := ⟨_, rfl⟩
  have z : ∀ y ∈ D.X, ad D.L ℝ y *ᵥ u = 0 := fun y hy => by
    have := (w140793.2 u).2 y hy
    rwa [show e *ᵥ u = 0 by rw [hu, mulVec_sub, mulVec_mulVec, mulVec_mulVec, h, sub_self], sub_zero] at this
  have w145165 : u = w729349 (a *ᵥ Pi.single j 1 - a' *ᵥ Pi.single j 1) := by
    rw [hu, L.w506176, L.w506176]
    exact funext fun _ => (Rat.cast_sub _ _).symm
  have key : ∀ b, w872068 D b → ∀ v, (w343542 b *ᵥ v) ⬝ᵥ w825663 D.L ℝ *ᵥ u = v ⬝ᵥ w825663 D.L ℝ *ᵥ u := fun b p v => by
    have : w343542 b *ᵥ u = u := by rw [w145165, L.w506176, p.2 _ (w145165 ▸ z)]
    conv_rhs => rw [← L.w954675.w825663 (w240050.K.w011259 p.1).1.2 (w240050.K.w903344 p.1), ← mulVec_mulVec, this, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose]
  have u0 : u = 0 := by_contra fun n => (D.mem.2.dotProduct_mulVec_pos n).ne' (by
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z _ w964983.P.w350410,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, neg_eq_zero]
    nth_rw 1 [hu]
    rw [sub_dotProduct, key a q, key a' q', sub_self])
  have := congrFun (w145165.symm.trans u0) i
  simpa [w729349, sub_eq_zero] using this

include H
theorem w861473 (m : γ ∈ D.w499190 N) (hy : y ∈ D.X) :
    f (v089970 γ y) = D.w825404 (v930430 D γ) y ^ w * f y ↔ w964983.v276258 D γ w f y = f y :=
  (mul_comm (f y) _ ▸ div_eq_iff (pow_ne_zero w (w964983.P.w733844 H.cn (w206181 m) hy).1)).symm
theorem w925973 (q : w872068 D a') (hx : x ∈ D.X) : v276258 D (w343542 a') w (v276258 D (w343542 a) w f) x = v276258 D (w343542 (a * a')) w f x := by
  rw [w240050.K.w736954 H.cn _ (w425014 H q) hx, L.w932100]
theorem w596803 (q : w872068 D a) (q' : w872068 D a') : w872068 D (a * a') := ((H.el D).2.1 a q).2.2.1 a' q'
include w899098 in
theorem w544070 (w314287 : 0 < N) (m : D.w387038 N w f) : w879198 D w f := by
  obtain ⟨Δ, a1, a2, a3⟩ := w240050.K.v302180 (Γ := D.w499190 N) (Λ := D.w499190 3) fun z => ((w899098 D).1 _ w314287).2.index_ne_zero
    (Subgroup.relIndex_eq_zero_of_le_right ((w899098 D).1 3 three_pos).1 z)
  refine ⟨m.1, (a1.image fun γ (y : D.X) => w964983.v276258 D γ w f y).subset ?_⟩
  rintro _ ⟨γ, b, rfl⟩
  obtain ⟨δ, w747348, w583709⟩ := a3 γ b
  refine ⟨δ, w747348, funext fun y => (w414819 (fun x hx => (w861473 H w583709 hx).1 (m.2 _ w583709 x hx)) (a2 w747348) y.2).symm.trans ?_⟩
  rw [w681958 H.cn (a2 w747348) y.2, inv_mul_cancel_right]
include lv
theorem w956093 {r : ℕ} {ξ η : w295602 D.n ℝ → Fin r → ℂ} (B : w053045 N w η) (v : 3 ∣ N) (s : d.σ = c.σ) (p : d.y = c.y) (w707046 : K.w031389 c w ξ η)
    (w083718 : K.w031389 d w ξ η) (m : β ∈ D.w499190 3) (z : d.y' = v089970 β c.y') : β ∈ D.w499190 N := by
  obtain ⟨⟨_, b, -⟩, -⟩ := B
  have s0 := pow_ne_zero w d.ok.2.2.2.1
  obtain ⟨γ, n, t⟩ := (b.sep _ c.ok.2.1 _ d.ok.2.1).1 ⟨c.s ^ w / d.s ^ w, div_ne_zero (pow_ne_zero w c.ok.2.2.2.1) s0,
    funext fun i => mul_left_cancel₀ s0 (by
      rw [← (w957165 H (w083718 i)).2.2.1, s, p, (w957165 H (w707046 i)).2.2.1, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ s0])⟩
  have := w964983.P.v456095 lv dvd_rfl c.ok.2.1 ⟨β⁻¹ * γ, mul_mem (inv_mem m) (w912113 v n)⟩ (by rw [w963817, ← t, z, w303234])
  rwa [inv_mul_eq_one.1 (congrArg Subtype.val this)]

variable (B : w053045 3 k θ) (w140793 : w705121 D e)
include B
include w899098 K in
theorem w359074 (q : w872068 D a) (w314287 : 0 < N) : ∃ d, 0 < d ∧ ∀ w f, k ∣ w → D.w387038 N w f → D.w387038 (N * d) w (v276258 D (w343542 a) w f) := by
  obtain ⟨d, d0, h⟩ := w240050.K.conj H.cn lv q.1
  refine ⟨d, d0, fun w f v m => ⟨(w194604 (K := K) H B v (w544070 H w899098 w314287 m) q).1, fun γ n y hy => (w861473 H n hy).2 ?_⟩⟩
  obtain ⟨β, b, z⟩ := h N γ n
  rw [w240050.K.w081364, w240050.K.w736954 H.cn _ (w240050.K.w818455 H.cn n) hy, ← z, ← w240050.K.w736954 H.cn _ (w425014 H q) hy, ← w240050.K.w081364]
  exact congrArg (· / _) ((w861473 H b ((w425014 H q).2 y hy)).1 (m.2 β b _ ((w425014 H q).2 y hy)))
include w140793
include K in
theorem w892642 (c : w773707 D) (q : w872068 D a) (q' : w872068 D a') (hx : x ∈ D.X)
    (h : ∀ i, v276258 D (w343542 a) k (θ · i) =ᶠ[𝓝[D.X] x] v276258 D (w343542 a') k (θ · i)) : ∃ β ∈ D.w499190 3, a = w430843 β * a' ∧
      ∀ N w r (η : w295602 D.n ℝ → Fin r → ℂ), w053045 N w η → 3 ∣ N →
        (∀ i, v276258 D (w343542 a) w (η · i) =ᶠ[𝓝[D.X] x] v276258 D (w343542 a') w (η · i)) → β ∈ D.w499190 N := by
  obtain ⟨m, m1, w066881, -, w258653, -, w399601⟩ := w754151 K H c q hx
  obtain ⟨n, n1, w570428, -, w809400, -, w539055⟩ := w754151 K H c q' hx
  have p : ∀ w f, f ∈ D.w414667 → v276258 D (w343542 a) w f =ᶠ[𝓝[D.X] x] v276258 D (w343542 a') w f →
      K.J n w (v276258 D (w343542 a') w f) f ∧ K.J m w (v276258 D (w343542 a') w f) f := fun w f z y => ⟨w539055 w f (w499379 H z ((w425014 H q').2 x hx)),
    (w399097 K H.w648164 (w399601 w f (w499379 H z ((w425014 H q).2 x hx)))).2 (w066881 ▸ y)⟩
  obtain ⟨β, w747348, w583709, w462446, -⟩ := w312434 H B w140793 (η := w113903 D a' k θ) (fun i => (p _ _ (B.2.2.1 i).1 (h i)).1) (m1.trans n1.symm)
    (w066881.trans w570428.symm) fun i => (p _ _ (B.2.2.1 i).1 (h i)).2
  have w105579 := w596803 H (w965241 H w747348) q'
  exact ⟨β, w747348, inj w140793 q w105579 (by rw [← w745872 K H c w140793 q, ← w745872 K H c w140793 w105579, w728465, w510114, ← w258653, ← w809400, w462446 n1]),
    fun N w r η C v h => w956093 H lv (ξ := w113903 D a' w η) C v (m1.trans n1.symm) (w066881.trans w570428.symm)
      (fun i => (p _ _ (C.2.2.1 i).1 (h i)).1) (fun i => (p _ _ (C.2.2.1 i).1 (h i)).2) w747348 w583709⟩
include bs w899098
variable (w707046 : K.w031389 c k θ θ) (t : w052118 c.σ (K.w031389 · k θ θ)) (w314287 : 0 < N) (v : 3 ∣ N)
include w707046 t w314287 v
theorem v709014 (q : w872068 D a) (q' : w872068 D a') (h : ∀ w f f', k ∣ w → w879198 D w f → D.w387038 N w f' → K.J c w f f' →
    ∃ F, K.J d w F (v276258 D (w343542 a) w f') ∧ K.J d w F (v276258 D (w343542 a') w f')) : ∃ β ∈ D.w499190 N, a = w430843 β * a' := by
  have p : ∀ w f', k ∣ w → D.w387038 N w f' → v276258 D (w343542 a) w f' =ᶠ[𝓝[D.X] d.y'] v276258 D (w343542 a') w f' := fun w f' u m => by
    obtain ⟨f, z, -⟩ := v105279 H B w707046 t (ι := Unit) (fun _ => u) fun _ => w544070 H w899098 w314287 m
    obtain ⟨F, j, j'⟩ := h w _ f' u (z ()).1 m (z ()).2
    exact ((w957165 H j).2.2.2 _).1 j'
  obtain ⟨β, -, b, z⟩ := w892642 (K := K) H lv B w140793 c q q' d.ok.2.1 fun i => p _ _ dvd_rfl (w135963 v (B.2.2.1 i))
  obtain ⟨j, r, η, C⟩ := bs D N k w314287 v B.2.1
  exact ⟨β, z _ _ _ η C v fun i => p _ _ (dvd_mul_right k j) (C.2.2.1 i), b⟩
theorem w904118 (h : v208099 K k c N g a) (h' : v208099 K k c N g a') : ∃ β ∈ D.w499190 N, a = w430843 β * a' :=
  v709014 H lv w899098 bs B w140793 w707046 t w314287 v h.1 h'.1 fun w f f' p q m j => ⟨_, h.2 w f f' p q m j, h'.2 w f f' p q m j⟩
theorem w133764 (hx : x ∈ D.X) : (∃ d, w661643 K k θ c N d ∧ d.y = x) ∧ ∃ d, w661643 K k θ c N d ∧ d.y' = x := by
  obtain ⟨j, r, η, C⟩ := bs D N k w314287 v B.2.1
  have R := fun i => w544070 H w899098 w314287 (C.2.2.1 i)
  obtain ⟨ξ, x1, w838305⟩ := v105279 H B w707046 t (fun _ => dvd_mul_right k j) R
  have key : ∀ d : w773707 D, d.σ = c.σ → K.w031389 d k θ θ → (∀ i, K.J d (k * j) (ξ i) (η · i)) → w661643 K k θ c N d :=
    fun d s w083718 p => ⟨s, w083718, fun w f f' u m m' J => by
      obtain ⟨F, f1, f2⟩ := v105279 H B w707046 t (w := fun o : Option (Fin r) => o.elim w fun _ => k * j)
        (f' := fun o => o.elim f' fun i => (η · i)) (Option.forall.2 ⟨u, fun _ => dvd_mul_right k j⟩)
        (Option.forall.2 ⟨w544070 H w899098 w314287 m', R⟩)
      obtain ⟨d', d1, d2, d3, w485701⟩ := f2 _ d.ok.1
      obtain ⟨β, w747348, w583709, -, w810668⟩ := w312434 H B w140793 d3 (s.trans d1.symm) d2.symm w083718
      have b := w956093 H lv (ξ := fun y i => ξ i y) C v (s.trans d1.symm) d2.symm (fun i => w317114 H (w485701 (some i)) (w390118 H
        (f1 _).1.1 (x1 i).1.1 c.ok.1 ((w399097 K H.w648164 (f1 (some i)).2).1 (x1 i).2)) fun _ _ => rfl) p w747348 w583709
      exact (w810668 w f f' u).2 (w317114 H (w485701 none) (w390118 H (f1 _).1.1 m.1 c.ok.1 ((w399097 K H.w648164 (f1 none).2).1 J))
        fun y hy => ((w861473 H b hy).1 (m'.2 β b y hy)).symm)⟩
  obtain ⟨η', w223984, y2⟩ := up H B w707046 (fun x hx => (t x hx).2) (fun _ => dvd_mul_right k j) fun i => (x1 i).1
  exact ⟨(w838305 x hx).imp fun d h => ⟨key d h.1 h.2.2.1 h.2.2.2, h.2.1⟩, (y2 x hx).imp fun d h => ⟨key d h.1.1 h.1.2.2 fun i =>
    w317114 H (h.2 i) (fun _ _ => rfl) (w390118 H (w223984 i).1.1 (R i).1 c.ok.2.1 (((w957165 H (w223984 i).2).2.2.2 _).1 (x1 i).2)), h.1.2.1⟩⟩

omit B w140793 w707046 t w314287 v in
theorem w532320 (w733344 : w646023) : w785010 := by
  intro D K k r θ B e c w140793 he w707046 t
  classical
  have ex : ∀ N g, ∃ a, w872068 D g → w872068 D a ∧ (0 < N → 3 ∣ N → v208099 K k c N g a) := fun N g => by
    by_cases h : w872068 D g ∧ 0 < N ∧ 3 ∣ N
    · obtain ⟨d, ⟨d1, d2, d3⟩, w485701⟩ := (w133764 H lv w899098 bs B w140793 w707046 t h.2.1 h.2.2 ((w425014 H h.1).2 _ c.ok.1)).1
      obtain ⟨a, q, -, -, p⟩ := (w733344 D K k r θ B e c w140793 he w707046 t).2 g d h.1 d1 w485701 d2
      exact ⟨a, fun _ => ⟨q, fun _ _ => ⟨q, by
        rintro _ f f' ⟨j, rfl⟩ m m' J
        exact p j f f' (d3 _ f f' (dvd_mul_right k j) m m' J)⟩⟩⟩
    · exact ⟨g, fun q => ⟨q, fun a b => (h ⟨q, a, b⟩).elim⟩⟩
  choose ν hν using ex
  have U := fun N g a a' (w314287 : 0 < N) (v : 3 ∣ N) => w904118 (g := g) (a := a) (a' := a') H lv w899098 bs B w140793 w707046 t w314287 v
  refine ⟨ν, ⟨fun N g q => ⟨(hν N g q).1, fun N' w314287 v u => U N g _ _ (Nat.pos_of_dvd_of_pos u w314287) v
      (((hν N' g q).2 w314287 (v.trans u)).le u) ((hν N g q).2 (Nat.pos_of_dvd_of_pos u w314287) v)⟩, fun N g g' w314287 v q q' => ?_,
    fun N w314287 v γ m => ⟨?_, ?_⟩, fun δ p hp q z => ?_⟩,
    fun N j f f' g w314287 v q => ((hν N g q).2 w314287 v).2 _ f f' (dvd_mul_right k j)⟩
  · obtain ⟨d, d0, h⟩ := w359074 (K := K) H lv w899098 B (hν N g q).1 w314287
    refine ⟨_, mul_pos w314287 d0, dvd_mul_right N d, fun M M0 u => ?_⟩
    have p := (hν M g' q').2 M0 ((v.mul_right d).trans u)
    simp only [mul_assoc]
    exact U N _ _ _ w314287 v ((hν N _ (w596803 H q q')).2 w314287 v) ⟨w596803 H (hν N g q).1 p.1, fun w f f' s m m' J =>
      w317114 H (p.2 w _ _ s (w194604 (K := K) H B s m q) (w135963 u (h w f' s m')) (((hν N g q).2 w314287 v).2 w f f' s m m' J))
        (fun _ => w925973 H q') fun _ => w925973 H p.1⟩
  · have p := (hν N _ (w965241 H m)).2 w314287 v
    have s : ∀ i, ∀ x ∈ D.X, v276258 D (w343542 (w430843 γ)) k (θ · i) x = θ x i := fun i x hx => by rw [w536385, w666471 H.cn (B.2.2.1 i) m hx]
    obtain ⟨β, b, z, -⟩ := w892642 (K := K) H lv B w140793 c p.1 (w965241 H m) c.ok.2.1 fun i => ((w957165 H (p.2 _ _ _ dvd_rfl (w091033 H B i)
      (w135963 v (B.2.2.1 i)) (w707046 i))).2.2.2 _).1 (w317114 H (w707046 i) (fun x hx => (s i x hx).symm) fun x hx => (s i x hx).symm)
    exact ⟨_, mul_mem b m, z.trans (w697218 β γ).symm⟩
  · obtain ⟨u, u1, -, w991243, -, w801816⟩ := post K H c (w965241 H m)
    obtain ⟨d, ⟨d1, d2, d3⟩, w485701⟩ := (w133764 H lv w899098 bs B w140793 w707046 t w314287 v u.ok.2.1).2
    obtain ⟨-, β, b, -, -, p⟩ := H.un D K k r θ B e u d θ w140793 (fun i => (w801816 _ _ _ (B.2.2.1 i).1).2 (w317114 H (w707046 i)
      (fun _ _ => rfl) fun x hx => by rw [w536385, w666471 H.cn (B.2.2.1 i) m hx])) (d1.trans u1.symm) w485701 d2
    simp only [w697218]
    refine ⟨β, b, U N _ _ _ w314287 v ((hν N _ (w965241 H b)).2 w314287 v) ⟨w965241 H m, ?_⟩⟩
    rintro _ f f' ⟨j, rfl⟩ n n' J
    exact (w801816 _ _ _ n'.1).1 (w536385 (γ := β) ▸ (p j f f').1 (d3 _ f f' (dvd_mul_right k j) n n' J))
  obtain ⟨d, d1, rfl, d3⟩ := (t p hp).1
  have w681963 : ∀ i j, d.σ (e i j) = e i j := d1 ▸ he
  obtain ⟨δ', q', -, p1, p2⟩ := (w733344 D K k r θ B e d w140793 w681963 d3 (d1 ▸ t)).2 δ d q rfl z.symm d3
  have ch := (H.f670928 D e w140793).2.2.1 d w681963
  refine ⟨δ', d.h, q', d.ok.2.2.1, ch, ?_, fun N w314287 v => ?_⟩
  · rw [show (e * w343542 δ').map ofReal = e.map ofReal * v083616 D δ' from Matrix.map_mul (f := ofRealHom),
      show (e * w343542 δ).map ofReal = e.map ofReal * v083616 D δ from Matrix.map_mul (f := ofRealHom), ← w745872 K H c w140793 q, ← w745872 K H c w140793 q',
      mul_assoc, ← ch, ← mul_assoc, p1, mul_assoc]
  have p := (hν N δ q).2 w314287 v
  obtain ⟨n, n0, h⟩ := w359074 (K := K) H lv w899098 B p.1 w314287
  obtain ⟨d', ⟨e1, e2, w694113⟩, w033666⟩ := (w133764 H lv w899098 bs B w140793 w707046 t (mul_pos w314287 n0) (v.mul_right n) hp).1
  obtain ⟨κ, w456038, -, -, w475049⟩ := w312434 H B w140793 d3 (e1.trans d1.symm) w033666 e2
  have w303567 := w965241 H w456038
  obtain ⟨β, b, y⟩ := v709014 (d := d) H lv w899098 bs B w140793 w707046 t w314287 v (w596803 H p.1 w303567) (w596803 H w303567 q') fun w f f' s m m' J =>
    ⟨v276258 D (w343542 δ) w f, w317114 H ((w475049 _ _ _ s).1 (w694113 _ _ _ s (w194604 (K := K) H B s m q) (h w f' s m') (p.2 w f f' s m m' J)))
      (fun _ _ => rfl) fun x hx => by rw [← w536385, w925973 H w303567 hx], by
      obtain ⟨j, rfl⟩ := id s
      exact w317114 H (p2 j _ _ ((w475049 _ _ _ s).1 (w694113 _ _ _ s m (w135963 (dvd_mul_right N n) m') J))) (fun _ _ => rfl)
        fun x hx => by rw [← w536385, w925973 H q' hx]⟩
  exact ⟨κ, w456038, β, b, by rw [w697218, mul_assoc (w430843 β), ← y, mul_assoc, show w430843 κ * w430843 κ⁻¹ = 1 from (L.w619373 κ).1, mul_one]⟩

omit H B w140793 w707046 t w314287 v in
theorem w053627 (cn : w964983.w731612) (w040329 : w650551) (w648164 : w410158) (f670928 : w348088) (it : w291498) (rk : w094337) (un : w747509) (w384715 : w705571) (w283160 : w846882) (el : w159209)
    (w733344 : w646023) : w785010 := w532320 ⟨cn, w040329, w648164, f670928, it, rk, un, w384715, w283160, el⟩ lv w899098 bs w733344

end w581521.w240050.w837581
