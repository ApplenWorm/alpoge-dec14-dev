import P.M75348

set_option autoImplicit false
noncomputable section
namespace w581521.w568236
open Filter PowerSeries Matrix
variable {R R' A A' W n : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A'] [AddCommGroup W] [Fintype n]
  [DecidableEq n] {m m' : ℕ}
attribute [local instance 10000] Ring.toIntAlgebra AddCommGroup.toIntModule

def v333374 (I : Fin m → ℕ) : List (Fin m) := (List.finRange m).flatMap fun i => List.replicate (I i) i
theorem w889018 (I : Fin m → ℕ) (j : Fin m) : (v333374 I).count j = I j := by
  rw [v333374, List.count_flatMap, ← Fin.sum_univ_def]; simp [List.count_replicate]
def w857491 (D : Fin m → AddMonoid.End W) (I : Fin m → ℕ) : AddMonoid.End W := ((v333374 I).map D).prod
variable {D : Fin m → AddMonoid.End W}
theorem w451870 : w857491 D 0 = 1 := by
  rw [w857491, show v333374 0 = [] from List.flatMap_eq_nil_iff.2 fun _ _ => rfl]; rfl
theorem w571527 (h : ∀ i j, Commute (D i) (D j)) (I : Fin m → ℕ) (j : Fin m) : w857491 D (I + Pi.single j 1) = w857491 D I * D j := by
  rw [w857491, ((List.perm_iff_count (l₂ := v333374 I ++ [j])).2 fun i => by
    by_cases e : j = i <;> simp [w889018, e, List.count_singleton]).map D |>.prod_eq'
      (List.pairwise_map.2 (List.pairwise_of_forall h))]
  simp [w857491]
namespace w727035
variable (F : w727035 A) {F' : w727035 A'} (u : Fin m → A) (l : W →+ A) {δ : w927134 A}
variable (D) in
def T : W →+ A where
  toFun w := F.S u fun I => l (w857491 D I w)
  map_zero' := by simp only [map_zero]; exact map_zero _
  map_add' v w := by simp only [map_add]; exact map_add (F.S u) _ _
def w688233 (δ : w927134 A) : Prop := δ F.π = 0 ∧ ∀ k, ∀ z ∈ F.J k, δ z ∈ F.J k
theorem w726233 : F.w603763.w688233 v608009 := ⟨w317989 _, F.w592204⟩
theorem w226109 (a : A) : (C a, a) ∈ w779923 constantCoeff := constantCoeff_C a
theorem w122193 {z w : A⟦X⟧ × A} (h : z ∈ F.ev) (k : w ∈ F.ev) (e : z.1 - w.1 = 0) : z.2 = w.2 :=
  sub_eq_zero.1 (F.w733208 (e ▸ (sub_mem h k : (z.1 - w.1, z.2 - w.2) ∈ _)))
theorem v105993 (w : W) : F.T D 0 l w = l w := (F.v834778 _).trans (by rw [w451870]; rfl)
variable {F u l}
theorem w241932 {Γ : Subring (A × A')} (c : F.w056596 F' Γ) {u' l'} (hu : ∀ i, (u i, u' i) ∈ Γ) (hl : ∀ w, (l w, l' w) ∈ Γ) (w : W) :
    (F.T D u l w, F'.T D u' l' w) ∈ Γ := c.S hu fun _ => hl _
theorem w869804 (h : ∀ i j, Commute (D i) (D j)) (r : F.w688233 δ) {α : Fin m → A} {ι : Type} [Fintype ι] {β : ι → A} {l' : ι → W →+ A}
    (e : ∀ w, δ (l w) = ∑ j, α j * l (D j w) - ∑ c, β c * l' c w) (w : W) :
    δ (F.T D u l w) = ∑ j, (α j + F.π * δ (u j)) * F.T D u l (D j w) - ∑ c, β c * F.T D u (l' c) w := by
  have c : ∀ I j, D j (w857491 D I w) = w857491 D I (D j w) := fun I j => DFunLike.congr_fun
    (Commute.list_prod_right _ _ (List.forall_mem_map.2 fun i _ => h j i)).eq w
  refine (F.w957972 u _ δ r.1 r.2).trans ?_
  rw [show (fun I => δ (l (w857491 D I w))) = ∑ j, α j • (fun I => l (w857491 D I (D j w))) - ∑ c, β c • fun I => l' c (w857491 D I w) by
    ext I; simp [e, c]]
  simp only [map_sub, map_sum, map_smul, w571527 h, add_mul, Finset.sum_add_distrib, smul_eq_mul]
  exact (sub_add_eq_add_sub _ _ _).trans rfl
def v458770 (u : Fin m → A) (i : Fin m) : A⟦X⟧ := C (u i) * X
theorem w407814 (i : Fin m) : (v458770 u i, (0 : Fin m → A) i) ∈ w779923 constantCoeff := show constantCoeff (C (u i) * X) = 0 by simp
theorem w114934 (i : Fin m) : (v458770 u i, u i) ∈ F.ev := by simpa [v458770] using mul_mem (F.w194685 (u i)) F.w695311
theorem w531073 (i : Fin m) : v608009 (v458770 u i) = C (u i) := by rw [v458770, v608009.leibniz, w317989, w455588]; simp
variable (F u l) in
theorem w228768 (h : ∀ i j, Commute (D i) (D j)) : ∃ L : W →+ A⟦X⟧, ∀ w, constantCoeff (L w) = l w ∧ (L w, F.T D u l w) ∈ F.ev ∧
    v608009 (L w) = ∑ j, C (F.π * u j) * L (D j w) := ⟨F.w603763.T D (v458770 u) (C.toAddMonoidHom.comp l), fun w =>
  ⟨Eq.trans (w241932 F.w240283 w407814 (l := C.toAddMonoidHom.comp l) (l' := l) (fun _ => w226109 _) w) (F.v105993 l w), w241932 F.w633870 w114934 (fun _ => F.w194685 _) w,
    (w869804 h F.w726233 (α := 0) (β := Empty.elim) (l' := Empty.elim) (fun _ => (w317989 _).trans (by simp)) w).trans (by
      simp only [w531073, map_mul, Pi.zero_apply, zero_add, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]; rfl)⟩⟩
end w727035

structure w915899 (R n : Type) [CommRing R] [Fintype n] (m : ℕ) where
  d : Fin m → w927134 R
  B : Fin m → Matrix n n R
  w067924 : ∀ i j f, d i (d j f) = d j (d i f)
  w642268 : ∀ i j, (B j).map (d i) + B j * B i = (B i).map (d j) + B i * B j
namespace w915899
open w727035
variable (a : w915899 R n m) (F : w727035 A) {F' : w727035 A'} (x : R →+* A) (u : Fin m → A) {δ : w927134 A}
def v426578 (i : Fin m) : AddMonoid.End R := (a.d i).toLinearMap.toAddMonoidHom
@[simp] theorem w299163 (i : Fin m) (f : R) : a.v426578 i f = a.d i f := rfl
def o097893 (i : Fin m) : AddMonoid.End (n → R) := AddMonoidHom.mk' (fun v => a.d i ∘ v + v ᵥ* a.B i) fun v w => by
  ext; simp only [add_vecMul, Pi.add_apply, Function.comp_apply, map_add]; ring
theorem w205719 (i : Fin m) (v : n → R) : a.o097893 i v = a.d i ∘ v + v ᵥ* a.B i := rfl
theorem v989340 (i j : Fin m) : Commute (a.v426578 i) (a.v426578 j) := AddMonoidHom.ext (a.w067924 i j)
theorem w759003 {k : Type} (δ : w927134 A) (M : Matrix k n A) (N : Matrix n n A) : (M * N).map δ = M.map δ * N + M * N.map δ := by
  ext i j; simp [mul_apply, Finset.sum_add_distrib, add_comm, mul_comm]
theorem v821721 (i j : Fin m) : Commute (a.o097893 i) (a.o097893 j) := AddMonoidHom.ext fun v => funext fun c => by
  have e := fun i j => congrFun (congrFun (w759003 (a.d i) (of fun _ : Unit => v) (a.B j)) ()) c
  have := congrFun (congrArg (v ᵥ* ·) (a.w642268 i j)) c
  change ∀ i j, a.d i ((v ᵥ* a.B j) c) = (a.d i ∘ v ᵥ* a.B j) c + (v ᵥ* (a.B j).map (a.d i)) c at e
  change a.d i (a.d j (v c) + _) + ((a.d j ∘ v + v ᵥ* a.B j) ᵥ* a.B i) c = a.d j (a.d i (v c) + _) + ((a.d i ∘ v + v ᵥ* a.B i) ᵥ* a.B j) c
  simp only [map_add, e, add_vecMul, vecMul_add, vecMul_vecMul, Pi.add_apply, a.w067924 i j] at this ⊢
  linear_combination this
theorem w576376 [Module R W] (h : ∀ i j, Commute (D i) (D j)) (z : ∀ i (f : R) w, D i (f • w) = a.d i f • w + f • D i w)
    {l : W →+ A} (e : ∀ (f : R) w, l (f • w) = x f * l w) (f : R) (w : W) :
    F.T D u l (f • w) = F.T a.v426578 u x f * F.T D u l w := by
  obtain ⟨L, hL⟩ := F.w228768 u l h
  obtain ⟨K, hK⟩ := F.w228768 u x a.v989340
  refine F.w122193 (hL _).2.1 (mul_mem (hK f).2.1 (hL w).2.1)
    (F.v665726 (g := fun p : R × W => L (p.1 • p.2) - K p.1 * L p.2) (fun p => ?_) (fun I t p => ?_) (f, w))
  · rw [map_sub, map_mul, (hL _).1, (hL _).1, (hK _).1, e]; exact sub_self _
  · convert sum_mem fun j (_ : j ∈ Finset.univ) => I.mul_mem_left (C (F.π * u j)) (add_mem (t (a.v426578 j p.1, p.2)) (t (p.1, D j p.2)))
    rw [map_sub, v608009.leibniz, (hL _).2.2, (hL _).2.2, (hK _).2.2, smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [z, map_add, w299163]; ring
theorem w668024 {f : R} {s : Finset (Fin m)} (h : ∀ i, a.d i f = if i ∈ s then 1 else 0) :
    F.T a.v426578 u x f = x f + ∑ i ∈ s, F.π * u i := by
  obtain ⟨K, hK⟩ := F.w228768 u x a.v989340
  have k : ∀ (f : R) (c : A), v608009 (K f) = C c → K f - (C (x f) + C c * X) = 0 := fun f c e => F.v665726 (g := fun _ : Unit => _)
    (fun _ => by simp [(hK f).1]) (fun I _ _ => by
      rw [map_sub, map_add, e, v608009.leibniz, w317989, w317989, w455588]; simp) ()
  have o := k 1 0 (by simp [(hK _).2.2])
  rw [map_zero, zero_mul, add_zero, map_one x, map_one C, sub_eq_zero] at o
  exact (F.w122193 (hK f).2.1 (add_mem (F.w194685 _) (mul_mem (F.w194685 _) F.w695311)) (k f (∑ i ∈ s, F.π * u i)
    (by simp [(hK _).2.2, h, apply_ite K, o]))).trans (congrArg (x f + ·) (mul_one _))
def v685860 : R →+* A where
  __ := F.T a.v426578 u x
  map_one' := (a.w668024 F x u (s := ∅) fun i => (a.d i).map_one_eq_zero).trans (by simp)
  map_mul' := a.w576376 F x u a.v989340 (fun i f w => ((a.d i).leibniz f w).trans ((add_comm _ _).trans (congrArg (· + _)
    (mul_comm _ _)))) (map_mul x)
def la (b : n) : (n → R) →+ A := (x : R →+ A).comp (Pi.evalAddMonoidHom _ b)
def Y : Matrix n n A := of fun c b => F.T a.o097893 u (la x b) (Pi.single c 1)
theorem w138467 {t : Fin m → R} (h : ∀ i j, a.d i (t j) = if i = j then 1 else 0) (j : Fin m) :
    a.v685860 F x u (t j) = x (t j) + F.π * u j := (a.w668024 F x u (s := {j}) fun i => by simp [h]).trans (by simp)
theorem w270326 : a.v685860 F x 0 = x := RingHom.ext (F.v105993 _)
theorem w536150 : a.Y F x 0 = 1 := Matrix.ext fun c b => (F.v105993 _ _).trans (by
  by_cases e : c = b <;> simp [la, e, one_apply])
theorem w574354 (v : n → R) (b : n) : F.T a.o097893 u (la x b) v = (a.v685860 F x u ∘ v ᵥ* a.Y F x u) b := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  refine Finset.sum_congr rfl fun c _ => a.w576376 F x u a.v821721 (fun i f w => funext fun c => ?_) (fun f w => map_mul x _ _) _ _
  simp [w205719, smul_vecMul, mul_add, mul_comm, add_assoc, add_left_comm]
variable {F x u}
theorem w813827 {Γ : Subring (A × A')} (c : F.w056596 F' Γ) {u'} {x' : R →+* A'} (hu : ∀ i, (u i, u' i) ∈ Γ) (hx : ∀ f, (x f, x' f) ∈ Γ) :
    (∀ f, (a.v685860 F x u f, a.v685860 F' x' u' f) ∈ Γ) ∧ ∀ i j, (a.Y F x u i j, a.Y F' x' u' i j) ∈ Γ :=
  ⟨w241932 c hu hx, fun _ _ => w241932 c hu (fun _ => hx _) _⟩
theorem w378780 (f : A →+* A') (c : F.w056596 F' (w779923 f)) :
    f.comp (a.v685860 F x u) = a.v685860 F' (f.comp x) (f ∘ u) ∧ (a.Y F x u).map f = a.Y F' (f.comp x) (f ∘ u) :=
  (a.w813827 c (x' := f.comp x) (u' := f ∘ u) (fun _ => rfl) fun _ => rfl).imp (fun h => RingHom.ext h) fun h => Matrix.ext h
theorem w643127 (r : F.w688233 δ) {α : Fin m → A} (e : ∀ f, δ (x f) = ∑ j, α j * x (a.d j f)) :
    (∀ f, δ (a.v685860 F x u f) = ∑ j, (α j + F.π * δ (u j)) * a.v685860 F x u (a.d j f)) ∧ (a.Y F x u).map δ =
      (∑ j, (α j + F.π * δ (u j)) • (a.B j).map (a.v685860 F x u)) * a.Y F x u - a.Y F x u * ∑ j, α j • (a.B j).map x := by
  refine ⟨fun f => (w869804 a.v989340 r (β := Empty.elim) (l' := Empty.elim) (fun f => (e f).trans (by simp)) f).trans
    (sub_zero _), Matrix.ext fun c b => (w869804 a.v821721 r (α := α) (β := fun c => (∑ j, α j • (a.B j).map x) c b) (l' := la x)
      (fun v => (e _).trans ?_) _).trans (congrArg₂ _ ?_ (Finset.sum_congr rfl fun _ _ => mul_comm _ _))⟩
  · simp only [Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    simp [la, w205719, vecMul, dotProduct, mul_add, Finset.mul_sum, mul_comm, mul_left_comm]
  · rw [Finset.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, w574354, show a.o097893 j (Pi.single c 1) = a.B j c by ext i; by_cases e : i = c <;> simp [w205719, e]]; rfl
theorem w581616 {Γ : Subring (A × A')} {M N : Matrix n n A} {M' N' : Matrix n n A'} (h : ∀ i j, (M i j, M' i j) ∈ Γ)
    (k : ∀ i j, (N i j, N' i j) ∈ Γ) (i j : n) : ((M * N) i j, (M' * N') i j) ∈ Γ := by
  rw [mul_apply, mul_apply, prod_mk_sum]; exact sum_mem fun c _ => mul_mem (h i c) (k c j)
theorem gen (b : w915899 R' n m') (η : R' →+* R) (t : Fin m' → R) (h : ∀ i f, a.d i (η f) = ∑ k, a.d i (t k) * η (b.d k f))
    {Γ : Matrix n n R} (fl : ∀ i, Γ.map (a.d i) + Γ * a.B i = (∑ k, a.d i (t k) • (b.B k).map η) * Γ)
    {y : R' →+* A} {u₀ v : Fin m' → A} (e : b.v685860 F y u₀ = x.comp η) (w573381 : ∀ k, a.v685860 F x u (t k) = x (t k) + F.π * v k)
    {M N : Matrix n n A} (s : b.Y F y u₀ * M = Γ.map x * N) : b.v685860 F y (u₀ + v) = (a.v685860 F x u).comp η ∧
      b.Y F y (u₀ + v) * M = Γ.map (a.v685860 F x u) * (a.Y F x u * N) := by
  obtain ⟨ρ, r1, r2⟩ := F.w687699 (m := m)
  have w575353 : ρ 0 = 0 := F.reg _ ((r2 0).symm.trans (if_pos rfl))
  obtain ⟨V, hV⟩ : ∃ V : Fin m' → A⟦X⟧, ∀ k, F.w603763.v195999 (w091367 r1) (v458770 u) (fun I => C (x (w857491 a.v426578 I (t k)))) = V k := ⟨_, fun _ => rfl⟩
  have w591178 : F.w056596 F.w603763 (w779923 C) := w747070 _ (fun k z n => by
    rw [w603763, RingHom.mem_ker, map_C, Ideal.Quotient.eq_zero_iff_mem.2 n, map_zero]) rfl
  have w105420 : ∀ k, (C (u₀ k) + V k, u₀ k) ∈ w779923 constantCoeff := fun k => by
    have := F.w240283.v195999 (w091367 r1) r1 (fun _ => w226109 _) (w407814 (u := u)) fun I => w226109 (x (w857491 a.v426578 I (t k)))
    rw [hV, w638952, w575353, zero_mul] at this
    simpa using add_mem (w226109 (u₀ k)) this
  have w844658 : ∀ k, (C (u₀ k) + V k, (u₀ + v) k) ∈ F.ev := fun k => add_mem (F.w194685 _) (show (_, _) ∈ _ by
    convert F.w633870.v195999 (w091367 r1) r1 (fun _ => F.w194685 _) (w114934 (u := u)) fun I => F.w194685 (x (w857491 a.v426578 I (t k)))
    · exact (hV k).symm
    · refine sub_eq_zero.1 (F.reg _ ((mul_sub _ _ _).trans (sub_eq_zero.2 (add_left_cancel ((w573381 k).symm.trans
        ((F.w836908 r1 u _ r2).trans ?_))))))
      rw [w451870]; rfl)
  obtain ⟨a1, a2⟩ := a.w643127 (u := v458770 u) (x := C.comp x) F.w726233 (α := 0) fun f => (w317989 _).trans (by simp)
  obtain ⟨w747348, w583709⟩ := b.w643127 (u := fun k => C (u₀ k) + V k) (x := C.comp y) F.w726233 (α := 0) fun f => (w317989 _).trans (by simp)
  obtain ⟨a3, w560602⟩ := a.w813827 F.w240283 (x := C.comp x) (x' := x) (w407814 (u := u)) fun _ => w226109 _
  obtain ⟨w462446, w810668⟩ := b.w813827 F.w240283 (x := C.comp y) (x' := y) w105420 fun _ => w226109 _
  obtain ⟨w531508, w142267⟩ := a.w813827 F.w633870 (x := C.comp x) (x' := x) (w114934 (u := u)) fun _ => F.w194685 _
  obtain ⟨w623347, w355749⟩ := b.w813827 F.w633870 (x := C.comp y) (x' := y) w844658 fun _ => F.w194685 _
  have w486047 : ∀ k, v608009 (a.v685860 F.w603763 (C.comp x) (v458770 u) (t k)) = F.w603763.π * v608009 (C (u₀ k) + V k) := fun k => by
    rw [show a.v685860 F.w603763 (C.comp x) (v458770 u) (t k) = C _ + C F.π * V k from hV k ▸ F.w603763.w836908 (w091367 r1) _ _ fun I => by
      rw [show F.w603763.co I = C (F.co I) from ((map_prod C _ _).trans (Finset.prod_congr rfl fun _ _ => w591178.dp _)).symm,
        ← map_zero C, ← apply_ite C, r2, map_mul]; rfl, map_add, map_add, v608009.leibniz, w317989, w317989, w317989, smul_zero, add_zero,
      zero_add, zero_add]; rfl
  rw [w270326] at a3
  rw [w536150] at w560602
  rw [e] at w462446
  simp only [Pi.zero_apply, zero_add, zero_smul, Finset.sum_const_zero, mul_zero, sub_zero, ← w486047] at a1 a2 w747348 w583709
  generalize a.v685860 F.w603763 (C.comp x) (v458770 u) = τ at *
  generalize b.v685860 F.w603763 (C.comp y) _ = τ' at *
  obtain rfl : τ' = τ.comp η := RingHom.ext fun f => sub_eq_zero.1 (F.v665726 (g := fun f => τ' f - τ (η f))
    (fun f => (map_sub _ _ _).trans (sub_eq_zero.2 ((w462446 f).trans (a3 _).symm))) (fun I s f => by
      convert sum_mem fun k (_ : k ∈ Finset.univ) => I.mul_mem_left (v608009 (τ (t k))) (s (b.d k f))
      simp only [map_sub, w747348, mul_sub, Finset.sum_sub_distrib, a1, h, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm (f := fun j k => _ * (_ * (_ * τ (η (b.d k f)))))]) f)
  refine ⟨RingHom.ext fun f => F.w122193 (w623347 f) (w531508 (η f)) (sub_self _), ?_⟩
  generalize a.Y F.w603763 (C.comp x) (v458770 u) = P at *
  generalize b.Y F.w603763 (C.comp y) _ = Q at *
  have c0 : ∀ M : Matrix n n A, (M.map C).map v608009 = 0 := fun M => Matrix.ext fun _ _ => w317989 _
  have g : (Γ.map τ).map v608009 + Γ.map τ * ∑ j, (F.w603763.π * v608009 (v458770 u j)) • (a.B j).map τ =
      (∑ k, v608009 (τ (t k)) • (b.B k).map (τ.comp η)) * Γ.map τ := by
    rw [show (Γ.map τ).map v608009 = ∑ j, (F.w603763.π * v608009 (v458770 u j)) • (Γ.map (a.d j)).map τ by
      ext i j : 2; simp [a1, Matrix.sum_apply], Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [mul_smul_comm, ← smul_add, ← Matrix.map_mul, ← Matrix.map_add _ (map_add τ), fl, a1, Finset.sum_smul]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.map_mul, ← smul_mul_assoc]
    congr 1; ext i j : 2; simp [Matrix.sum_apply, Finset.mul_sum, mul_assoc]
  have z : (Q * M.map C - Γ.map τ * (P * N.map C)).map v608009 =
      (∑ k, v608009 (τ (t k)) • (b.B k).map (τ.comp η)) * (Q * M.map C - Γ.map τ * (P * N.map C)) := by
    rw [Matrix.map_sub _ (map_sub (v608009 (A := A))), w759003, w759003, w759003, c0, c0, a2, w583709, mul_sub, ← mul_assoc _ (Γ.map τ), ← g]
    simp only [mul_zero, add_zero, add_mul, mul_assoc]
  refine Matrix.ext fun i j => F.w122193 (w581616 w355749 (N := M.map C) (fun _ _ => F.w194685 _) i j) (w581616 (M := Γ.map τ)
    (fun _ _ => w531508 _) (w581616 w142267 (N := N.map C) fun _ _ => F.w194685 _) i j)
      (F.v665726 (g := fun i => (Q * M.map C - Γ.map τ * (P * N.map C)) i j) (fun i => ?_) (fun I s i => ?_) i)
  · refine Eq.trans (sub_mem (w581616 w810668 (N := M.map C) (N' := M) (fun _ _ => w226109 _) i j) (w581616 (M := Γ.map τ)
      (M' := Γ.map x) (fun _ _ => a3 _) (w581616 w560602 (N := N.map C) (N' := N) fun _ _ => w226109 _) i j)) ?_
    rw [s, one_mul]; exact sub_self _
  · exact (congrArg (· ∈ I) (congrFun (congrFun z i) j)).mpr (sum_mem fun c _ => I.mul_mem_left _ (s c))
theorem w692588 {t : Fin m → R} (h : ∀ i j, a.d i (t j) = if i = j then 1 else 0) (v : Fin m → A) :
    a.v685860 F x (u + v) = a.v685860 F (a.v685860 F x u) v ∧ a.Y F x (u + v) = a.Y F (a.v685860 F x u) v * a.Y F x u := by
  simpa using a.gen a (.id R) t (by simp [h]) (Γ := 1) (fun i => by
    rw [show (1 : Matrix n n R).map (a.d i) = 0 by ext c e; by_cases l : c = e <;> simp [l]]; simp [h]) rfl
    (a.w138467 F _ v h) (M := 1) (N := a.Y F x u) (by simp)
theorem v284890 (b : w915899 R' n m') (η : R' →+* R) (t : Fin m' → R) (h : ∀ i f, a.d i (η f) = ∑ k, a.d i (t k) * η (b.d k f))
    {Γ : Matrix n n R} (fl : ∀ i, Γ.map (a.d i) + Γ * a.B i = (∑ k, a.d i (t k) • (b.B k).map η) * Γ) {v : Fin m' → A}
    (w573381 : ∀ k, a.v685860 F x u (t k) = x (t k) + F.π * v k) : b.v685860 F (x.comp η) v = (a.v685860 F x u).comp η ∧
      b.Y F (x.comp η) v * Γ.map x = Γ.map (a.v685860 F x u) * a.Y F x u := by
  simpa only [zero_add, mul_one] using a.gen b η t h fl (b.w270326 F _) w573381 (M := Γ.map x) (N := 1) (by simp [w536150])
end w915899

end w581521.w568236
