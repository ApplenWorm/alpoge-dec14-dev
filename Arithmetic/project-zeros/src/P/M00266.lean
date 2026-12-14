module
public import P.M57117
public import P.M38715
public import P.M65676
public import P.M69789
public import P.M60539
public import P.M02695
public import P.M51352

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : v556251) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem w767965 {P N : ℕ} {a b : O} (h : a - b ∈ Ideal.span {(P : O) ^ N}) (k i : κ × D) :
    ((P : ℤ) ^ N) ∣ v675756 ω (a • (1 : Matrix κ κ O)) k i - v675756 ω (b • (1 : Matrix κ κ O)) k i := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
  refine ⟨ω.repr (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) k.2, ?_⟩
  simp only [v675756, Matrix.smul_apply, smul_eq_mul]
  rw [← Finsupp.sub_apply, ← map_sub, ← sub_mul, ← sub_mul, ← hd]
  have e : d * (P : O) ^ N * (1 : Matrix κ κ O) k.1 i.1 * ω i.2
      = ((P : ℤ) ^ N) • (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem w266699 (a : O) {S S' : T.Sub (κ × D)} (h : S ≤ S') : w711097 T ω a S ≤ w711097 T ω a S' :=
  v747052.Sub.v146988 _ h

theorem w744615 (a : O) (S S' : T.Sub (κ × D)) :
    w711097 T ω a (S ⊔ S') = w711097 T ω a S ⊔ w711097 T ω a S' :=
  v747052.Sub.v732127 _ _ _

theorem w844730 (S : T.Sub (κ × D)) : w711097 T ω (0 : O) S = ⊥ := by
  have e : v675756 ω ((0 : O) • (1 : Matrix κ κ O)) = 0 := by
    ext p q; simp [v675756]
  simp only [w711097, w796711, e, v747052.Sub.w679744]

theorem w755931 (a b : O) (S : T.Sub (κ × D)) :
    w711097 T ω a (w711097 T ω b S) = w711097 T ω (a * b) S := by
  classical
  have e : v675756 ω (a • (1 : Matrix κ κ O)) * v675756 ω (b • (1 : Matrix κ κ O)) = v675756 ω ((a * b) • (1 : Matrix κ κ O)) := by
    rw [← w919850, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  simp only [w711097, w796711, v747052.Sub.v708928, e]

theorem w543501 (a b : O) (hab : a + b = 1) (X : T.Sub (κ × D)) :
    X ≤ w711097 T ω a X ⊔ w711097 T ω b X := by
  classical
  have h1 : v675756 ω (a • (1 : Matrix κ κ O)) + v675756 ω (b • (1 : Matrix κ κ O)) = 1 := by
    rw [← w282934, ← add_smul, hab, one_smul, w487452]
  rw [v747052.Sub.w432579]
  intro x hx
  refine v747052.Sub.v041526.mpr ⟨_, v747052.Sub.v501117.mpr ⟨x, hx, rfl⟩, _, v747052.Sub.v501117.mpr ⟨x, hx, rfl⟩, ?_⟩
  letI : Module ℤ T.W := T.mod
  rw [← w228837, h1, v834731]

theorem w822394 (P : Nat.Primes) (N : ℕ) :
    padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ N) = N := by
  haveI := Fact.mk P.2
  simp [padicValInt, Int.natAbs_pow, padicValNat.prime_pow]

theorem w119398 {P : ℕ} {ε : ℕ → O} (hε : w265047 P ε) : w265047 P (fun N => 1 - ε N) := by
  intro N
  refine ⟨?_, ?_⟩
  · convert (hε N).1 using 1; ring
  · convert neg_mem (hε N).2 using 1; ring

theorem w413031 {ι : Type} [Fintype ι] {X Z : T.Sub ι} (Y : T.Sub ι) (h : X ≤ Z) :
    (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z) := by
  refine le_antisymm ?_ (le_inf (sup_le_sup_left inf_le_left _) (sup_le h inf_le_right))
  rw [v747052.Sub.w432579]
  intro x hx
  obtain ⟨hxy, hz⟩ := v747052.Sub.v695908.mp hx
  obtain ⟨a, ha, b, hb, rfl⟩ := v747052.Sub.v041526.mp hxy
  have w746082 : b ∈ Z.1 := by
    have := sub_mem hz ((v747052.Sub.w432579.mp h) a ha)
    rwa [add_sub_cancel_left] at this
  exact v747052.Sub.v041526.mpr ⟨a, ha, b, v747052.Sub.v695908.mpr ⟨hb, w746082⟩, rfl⟩

theorem w256489 {P : Nat.Primes} (hT : T.v001542 P) {η : ℕ → O}
    {v : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (w573381 : w581611 T ω η v) (a : O) (N : ℕ)
    (h : a * η N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    w711097 T ω a (v κ) ≤ T.w857491 N (T.o.pow (κ × D)) := by
  have h1 : v κ ≤ w711097 T ω (η N) (T.o.pow (κ × D)) ⊔ T.w857491 N (T.o.pow (κ × D)) := by
    rw [← ((w573381 κ).2 N)]; exact le_sup_left
  refine (w266699 T ω a h1).trans ?_
  rw [w744615, w755931]
  refine sup_le ?_ (w766543.w889283 (T := T) (N : ℝ) (v675756 ω (a • (1 : Matrix κ κ O))))
  have h2 := w645948.w287448 (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := v675756 ω ((a * η N) • (1 : Matrix κ κ O))) (t' := v675756 ω ((0 : O) • (1 : Matrix κ κ O)))
    (fun k i => w767965 ω (by rwa [sub_zero]) k i) (le_refl (T.o.pow (κ × D)))
  rw [w822394] at h2
  refine h2.trans (sup_le ?_ le_rfl)
  have h3 := w844730 T ω (T.o.pow (κ × D))
  simp only [w711097, w796711] at h3
  rw [h3]
  exact bot_le

theorem w851507 {P : Nat.Primes} (hT : T.v001542 P) {η η' : ℕ → O}
    (hsum : ∀ N, η N + η' N = 1) (w728137 : ∀ N, η N * η' N ∈ Ideal.span {((P : ℕ) : O) ^ N})
    {v v' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (w573381 : w581611 T ω η v)
    (hv' : w581611 T ω η' v') (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (w961691 : w937777 T ω S) :
    (S ⊔ v' κ) ⊓ v κ ≤ S := by
  have hmem : (S ⊔ v' κ) ⊓ v κ ∈ T.C (κ × D) :=
    (T.C _).inf_mem ((T.C _).sup_mem hS (hv' κ).1) (w573381 κ).1
  refine v556251.w733473 hmem hS fun N => ?_
  refine (w543501 T ω (η N) (η' N) (hsum N) _).trans (sup_le ?_ ?_)
  · refine (w266699 T ω _ inf_le_left).trans ?_
    rw [w744615]
    exact sup_le_sup (w961691 _) (w256489 T ω hT hv' _ N (w728137 N))
  · exact ((w266699 T ω _ inf_le_right).trans
      (w256489 T ω hT w573381 _ N (by rw [mul_comm]; exact w728137 N))).trans le_sup_right

theorem w021222 {P : Nat.Primes} (hT : T.v001542 P) {ε : ℕ → O} (hε : w265047 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : w581611 T ω ε u)
    (hu' : w581611 T ω (fun N => 1 - ε N) u')
    (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (w961691 : w937777 T ω S) (hSo : S ≤ T.o.pow (κ × D)) :
    S = (S ⊓ u κ) ⊔ (S ⊓ u' κ) := by
  have p1 : ∀ N, ε N * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N => by
    convert neg_mem (hε N).1 using 1; ring
  have hA := w851507 T ω hT (η := ε) (η' := fun N => 1 - ε N)
    (fun N => add_sub_cancel _ _) p1 hu hu' S hS w961691
  have hB := w851507 T ω hT (η := fun N => 1 - ε N) (η' := ε)
    (fun N => sub_add_cancel _ _) (fun N => by rw [mul_comm]; exact p1 N) hu' hu S hS w961691
  have hc : (u κ ⊔ u' κ).1 = (T.o.pow (κ × D)).1 :=
    congrArg Subtype.val (w221970 T ω hT hε hu hu' (κ := κ)).1
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  rw [v747052.Sub.w432579]
  intro x hx
  have hxo : x ∈ (u κ ⊔ u' κ).1 := by
    rw [hc]; exact hSo hx
  obtain ⟨y, hy, z, hz, rfl⟩ := v747052.Sub.v041526.mp hxo
  have hyS : y ∈ S.1 := hA (v747052.Sub.v695908.mpr
    ⟨v747052.Sub.v041526.mpr ⟨y + z, hx, -z, neg_mem hz, by abel⟩, hy⟩)
  have w055033 : z ∈ S.1 := hB (v747052.Sub.v695908.mpr
    ⟨v747052.Sub.v041526.mpr ⟨y + z, hx, -y, neg_mem hy, by abel⟩, hz⟩)
  exact v747052.Sub.v041526.mpr ⟨y, v747052.Sub.v695908.mpr ⟨hyS, hy⟩, z, v747052.Sub.v695908.mpr ⟨w055033, hz⟩, rfl⟩

theorem w814697 {P : Nat.Primes} (hT : T.v001542 P) {ε : ℕ → O} (hε : w265047 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : w581611 T ω ε u)
    (hu' : w581611 T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (w961691 : w937777 T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (w791686 : w937777 T ω S') (w204268 : S' ≤ T.o.pow (κ × D)) :
    (S ⊔ S') ⊓ u κ = (S ⊓ u κ) ⊔ (S' ⊓ u κ) := by
  have hc := w221970 T ω hT hε hu hu' (κ := κ)
  have e1 := w021222 T ω hT hε hu hu' S hS w961691 hSo
  have e2 := w021222 T ω hT hε hu hu' S' hS' w791686 w204268
  have hX : (S ⊓ u κ) ⊔ (S' ⊓ u κ) ≤ u κ := sup_le inf_le_right inf_le_right
  have hY : ((S ⊓ u' κ) ⊔ (S' ⊓ u' κ)) ⊓ u κ = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right _ (sup_le inf_le_right inf_le_right)).trans
      (le_of_eq (by rw [inf_comm, hc.2])))
  have w694113 : S ⊔ S' = ((S ⊓ u κ) ⊔ (S' ⊓ u κ)) ⊔ ((S ⊓ u' κ) ⊔ (S' ⊓ u' κ)) := by
    conv_lhs => rw [e1, e2]
    exact sup_sup_sup_comm _ _ _ _
  rw [w694113, w413031 T _ hX, hY, sup_bot_eq]

theorem w621820 {P : Nat.Primes} (hT : T.v001542 P) {ε : ℕ → O} (hε : w265047 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : w581611 T ω ε u)
    (hu' : w581611 T ω (fun N => 1 - ε N) u')
    (t : Matrix κ' κ O) (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (w961691 : w937777 T ω S) (hSo : S ≤ T.o.pow (κ × D)) :
    w796711 T ω t S ⊓ u κ' = w796711 T ω t (S ⊓ u κ) := by
  have hc := w221970 T ω hT hε hu hu' (κ := κ')
  have e1 := w021222 T ω hT hε hu hu' S hS w961691 hSo
  have hX : w796711 T ω t (S ⊓ u κ) ≤ u κ' :=
    (v747052.Sub.v146988 _ inf_le_right).trans (w458782 T ω hT hε hu t)
  have hY : w796711 T ω t (S ⊓ u' κ) ≤ u' κ' :=
    (v747052.Sub.v146988 _ inf_le_right).trans (w458782 T ω hT (w119398 hε) hu' t)
  have e2 : w796711 T ω t S = w796711 T ω t (S ⊓ u κ) ⊔ w796711 T ω t (S ⊓ u' κ) := by
    conv_lhs => rw [e1]
    exact v747052.Sub.v732127 _ _ _
  have w694113 : w796711 T ω t (S ⊓ u' κ) ⊓ u κ' = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right _ hY).trans (le_of_eq (by rw [inf_comm, hc.2])))
  rw [e2, w413031 T _ hX, w694113, sup_bot_eq]

theorem w189083 {P : Nat.Primes} (hT : T.v001542 P) {ε : ℕ → O} (hε : w265047 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : w581611 T ω ε u)
    (hu' : w581611 T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (w961691 : w937777 T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (w791686 : w937777 T ω S') (w204268 : S' ≤ T.o.pow (κ × D)) (hle : S' ≤ S) :
    T.rel S S' = T.rel (S ⊓ u κ) (S' ⊓ u κ) + T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
  have hc := (w221970 T ω hT hε hu hu' (κ := κ)).2
  have w732350 : ∀ {A B : T.Sub (κ × D)}, A ≤ u κ → B ≤ u' κ → A ⊓ B = ⊥ := fun hA hB =>
    eq_bot_iff.mpr ((inf_le_inf hA hB).trans (le_of_eq hc))
  have w477127 : S' ⊓ u κ ≤ S ⊓ u κ := inf_le_inf_right _ hle
  have w294601 : S' ⊓ u' κ ≤ S ⊓ u' κ := inf_le_inf_right _ hle
  have w774472 : (S ⊓ u' κ) ⊓ (S ⊓ u κ) = ⊥ := by rw [inf_comm]; exact w732350 inf_le_right inf_le_right
  have w505118 : (S' ⊓ u κ) ⊓ (S ⊓ u' κ) = ⊥ := w732350 inf_le_right inf_le_right
  have e1 := w021222 T ω hT hε hu hu' S hS w961691 hSo
  have e2 := w021222 T ω hT hε hu hu' S' hS' w791686 w204268
  have a1 : (S ⊓ u κ) ⊔ (S ⊓ u' κ) = (S ⊓ u κ) ⊔ ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) := by
    rw [← sup_assoc, sup_eq_left.mpr w477127]
  have a2 : (S' ⊓ u κ) ⊔ (S ⊓ u' κ) = (S ⊓ u' κ) ⊔ ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) := by
    rw [sup_left_comm, sup_eq_left.mpr w294601]
  have c1 : T.rel ((S ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) = T.rel (S ⊓ u κ) (S' ⊓ u κ) := by
    rw [a1, w289466.w899563]
    refine w289466.v518576 _ ?_
    rw [inf_comm, w413031 T _ w477127, w774472, sup_bot_eq, inf_eq_right.mpr w477127]
  have c2 : T.rel ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) =
      T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
    rw [a2, w289466.w899563]
    refine w289466.v518576 _ ?_
    rw [inf_comm, sup_comm, w413031 T _ w294601, w505118, sup_bot_eq, inf_eq_right.mpr w294601]
  calc T.rel S S' = T.rel ((S ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) := by
        rw [← e1, ← e2]
    _ = _ := T.rel_add (sup_le_sup_left w294601 _) (sup_le_sup_right w477127 _)
    _ = _ := by rw [c1, c2]

theorem w044494 {P : Nat.Primes} (hT : T.v001542 P) {ε : ℕ → O} (hε : w265047 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : w581611 T ω ε u)
    (hu' : w581611 T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (w961691 : w937777 T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (w791686 : w937777 T ω S') (w204268 : S' ≤ T.o.pow (κ × D)) :
    T.rel S S' = T.rel (S ⊓ u κ) (S' ⊓ u κ) + T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
  have hI : S ⊓ S' ∈ T.C (κ × D) := (T.C _).inf_mem hS hS'
  have hIs : w937777 T ω (S ⊓ S') := fun a =>
    (v747052.Sub.v101918 _ S S').trans (inf_le_inf (w961691 a) (w791686 a))
  have w575353 : T.rel S S' = T.rel S (S ⊓ S') := w289466.v518576 _ (by rw [← inf_assoc, inf_idem])
  have r1 : ∀ v : T.Sub (κ × D), T.rel (S ⊓ v) (S' ⊓ v) = T.rel (S ⊓ v) ((S ⊓ S') ⊓ v) := fun v =>
    w289466.v518576 _ (by rw [inf_assoc S S' v, ← inf_assoc (S ⊓ v) S, inf_right_comm S v S, inf_idem])
  rw [w575353, r1 (u κ), r1 (u' κ)]
  exact w189083 T ω hT hε hu hu' S (S ⊓ S') hS w961691 hSo hI hIs (inf_le_left.trans hSo) inf_le_left

end w883580.Field
