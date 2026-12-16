import Target

/-- The centres: the first four sit on the vertical axis three units apart, and every
further centre sits far out along the first coordinate, again three units apart. -/
def cenDA15 {n : ℕ} (i : Fin n) : Point61 :=
  if i.val < 4 then (0, 0, 3 * (i.val : ℝ)) else (3 * (i.val : ℝ), 0, 0)

/-- The rational parametrisation of the horizontal unit circle. -/
noncomputable def ptDA15 (t : ℝ) : Point61 := ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2), 0)

/-- The vertical line through that point. -/
def lineDA15 (t : ℝ) : Set Point61 :=
  Set.range (fun s : ℝ => ptDA15 t + s • ((0, 0, 1) : Point61))

theorem posDA15 (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

theorem circDA15 (t : ℝ) : (ptDA15 t).1 ^ 2 + (ptDA15 t).2.1 ^ 2 = 1 := by
  have h := (posDA15 t).ne'
  simp only [ptDA15]
  field_simp
  ring

theorem memDA15 (t s : ℝ) : ((ptDA15 t).1, (ptDA15 t).2.1, s) ∈ lineDA15 t := by
  refine ⟨s, ?_⟩
  simp [ptDA15]

theorem lineMemDA15 {t : ℝ} {p : Point61} (hp : p ∈ lineDA15 t) :
    p.1 = (ptDA15 t).1 ∧ p.2.1 = (ptDA15 t).2.1 := by
  obtain ⟨s, hs⟩ := hp
  constructor <;> rw [← hs] <;> simp [ptDA15]

theorem isLineDA15 (t : ℝ) : line61 (lineDA15 t) := ⟨ptDA15 t, (0, 0, 1), by simp, rfl⟩

theorem selfMemDA15 (u : Point61) : u ∈ ball61 u := by
  simp [ball61]

theorem ballDisj1DA15 {u v : Point61} (h : 4 < (u.1 - v.1) ^ 2) :
    Disjoint (ball61 u) (ball61 v) := by
  rw [Set.disjoint_left]
  intro p hpu hpv
  simp only [ball61, Set.mem_setOf_eq] at hpu hpv
  nlinarith [sq_nonneg (p.2.1 - u.2.1), sq_nonneg (p.2.2 - u.2.2), sq_nonneg (p.2.1 - v.2.1),
    sq_nonneg (p.2.2 - v.2.2), sq_nonneg (p.1 - u.1 - (p.1 - v.1))]

theorem ballDisj3DA15 {u v : Point61} (h : 4 < (u.2.2 - v.2.2) ^ 2) :
    Disjoint (ball61 u) (ball61 v) := by
  rw [Set.disjoint_left]
  intro p hpu hpv
  simp only [ball61, Set.mem_setOf_eq] at hpu hpv
  nlinarith [sq_nonneg (p.1 - u.1), sq_nonneg (p.2.1 - u.2.1), sq_nonneg (p.1 - v.1),
    sq_nonneg (p.2.1 - v.2.1), sq_nonneg (p.2.2 - u.2.2 - (p.2.2 - v.2.2))]

theorem sepDA15 {a b : ℕ} (h : a ≠ b) : 4 < (3 * (a : ℝ) - 3 * (b : ℝ)) ^ 2 := by
  rcases Nat.lt_or_ge a b with hlt | hge
  · have hc : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith [Nat.cast_nonneg (α := ℝ) a]
  · have hlt : b < a := lt_of_le_of_ne hge (Ne.symm h)
    have hc : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith [Nat.cast_nonneg (α := ℝ) b]

theorem farDA15 {a : ℕ} (ha : 4 ≤ a) : 4 < (0 - 3 * (a : ℝ)) ^ 2 := by
  have hc : (4 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  nlinarith

theorem pairDA15 {n : ℕ} : Pairwise (fun i j : Fin n => Disjoint (ball61 (cenDA15 i))
    (ball61 (cenDA15 j))) := by
  intro i j hij
  have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
  by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
  · refine ballDisj3DA15 ?_
    simp only [cenDA15, if_pos hi, if_pos hj]
    exact sepDA15 hv
  · refine ballDisj1DA15 ?_
    simp only [cenDA15, if_pos hi, if_neg hj]
    exact farDA15 (not_lt.1 hj)
  · refine ballDisj1DA15 ?_
    simp only [cenDA15, if_neg hi, if_pos hj]
    have := farDA15 (not_lt.1 hi)
    nlinarith [this]
  · refine ballDisj1DA15 ?_
    simp only [cenDA15, if_neg hi, if_neg hj]
    exact sepDA15 hv

theorem injDA15 {n : ℕ} : Function.Injective (cenDA15 (n := n)) := by
  intro i j hij
  by_contra hne
  have hd : Disjoint (ball61 (cenDA15 i)) (ball61 (cenDA15 j)) := pairDA15 hne
  rw [Set.disjoint_left] at hd
  exact hd (selfMemDA15 _) (by rw [← hij]; exact selfMemDA15 _)

theorem tangDA15 (t a : ℝ) : tangent61 (0, 0, a) (lineDA15 t) := by
  have hc := circDA15 t
  refine ⟨((ptDA15 t).1, (ptDA15 t).2.1, a), ⟨memDA15 t a, ?_⟩, ?_⟩
  · simp only [ball61, Set.mem_setOf_eq]
    nlinarith
  · rintro p ⟨hp1, hp2⟩
    obtain ⟨hpx, hpy⟩ := lineMemDA15 hp1
    simp only [ball61, Set.mem_setOf_eq] at hp2
    rw [hpx, hpy] at hp2
    have hz : p.2.2 = a := by nlinarith
    have : p = (p.1, p.2.1, p.2.2) := rfl
    rw [this, hpx, hpy, hz]

theorem missDA15 (t : ℝ) {b : ℝ} (hb : 3 ≤ b) : Disjoint (lineDA15 t) (ball61 (b, 0, 0)) := by
  rw [Set.disjoint_left]
  intro p hp hq
  obtain ⟨hpx, hpy⟩ := lineMemDA15 hp
  have hc := circDA15 t
  simp only [ball61, Set.mem_setOf_eq] at hq
  rw [hpx] at hq
  have hX : (ptDA15 t).1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((ptDA15 t).2.1)]
  have hX1 : (ptDA15 t).1 ≤ 1 := by nlinarith [hX]
  have hq' : ((ptDA15 t).1 - b) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (p.2.1 - 0), sq_nonneg (p.2.2 - 0)]
  nlinarith [hq', hX1, hb]

def fourDA15 {n : ℕ} (hn : 4 ≤ n) : Finset (Fin n) :=
  Finset.map ⟨fun k : Fin 4 => ⟨k.val, lt_of_lt_of_le k.isLt hn⟩, fun a b hab => by
    apply Fin.ext
    simpa using congrArg Fin.val hab⟩ Finset.univ

theorem finjDA15 : Function.Injective lineDA15 := by
  intro t u htu
  have hm := memDA15 t 0
  rw [htu] at hm
  obtain ⟨hx, hy⟩ := lineMemDA15 hm
  have ht := (posDA15 t).ne'
  have hu := (posDA15 u).ne'
  simp only [ptDA15] at hx hy
  have hx' : (1 - t ^ 2) * (1 + u ^ 2) = (1 - u ^ 2) * (1 + t ^ 2) := by
    field_simp at hx
    linarith [hx]
  have hy' : 2 * t * (1 + u ^ 2) = 2 * u * (1 + t ^ 2) := by
    field_simp at hy
    linarith [hy]
  nlinarith [sq_nonneg (t - u), sq_nonneg (t + u), sq_nonneg (t * u - 1), sq_nonneg (t * u + 1)]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  refine ⟨cenDA15, injDA15, pairDA15, lineDA15, finjDA15, ?_⟩
  intro t
  refine ⟨isLineDA15 t, fourDA15 hn, ?_, ?_, ?_⟩
  · simp only [fourDA15, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · intro i hi
    simp only [fourDA15, Finset.mem_map, Finset.mem_univ, true_and] at hi
    obtain ⟨k, hk⟩ := hi
    have hiv : i.val < 4 := by
      rw [← hk]
      exact k.isLt
    have : cenDA15 i = (0, 0, 3 * (i.val : ℝ)) := by simp only [cenDA15, if_pos hiv]
    rw [this]
    exact tangDA15 t _
  · intro i hi
    have hiv : ¬ i.val < 4 := by
      intro h
      apply hi
      simp only [fourDA15, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨⟨i.val, h⟩, Fin.ext rfl⟩
    have hc : cenDA15 i = (3 * (i.val : ℝ), 0, 0) := by simp only [cenDA15, if_neg hiv]
    rw [hc]
    refine missDA15 t ?_
    have : (4 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast not_lt.1 hiv
    linarith
