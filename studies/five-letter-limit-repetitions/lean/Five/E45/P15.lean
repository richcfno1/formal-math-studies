import Five.E45.Data

namespace Five.E45
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

private theorem pass15_1 : Range w1 w5 1 501 :=
  oneRange _ _ 1 500 (by decide +kernel)

private theorem pass15_501 : Range w1 w5 501 1001 :=
  oneRange _ _ 501 500 (by decide +kernel)

private theorem pass15_1001 : Range w1 w5 1001 1501 :=
  oneRange _ _ 1001 500 (by decide +kernel)

private theorem pass15_1501 : Range w1 w5 1501 2001 :=
  oneRange _ _ 1501 500 (by decide +kernel)

private theorem pass15_2001 : Range w1 w5 2001 2501 :=
  oneRange _ _ 2001 500 (by decide +kernel)

private theorem pass15_2501 : Range w1 w5 2501 3001 :=
  oneRange _ _ 2501 500 (by decide +kernel)

private theorem pass15_3001 : Range w1 w5 3001 3501 :=
  oneRange _ _ 3001 500 (by decide +kernel)

private theorem pass15_3501 : Range w1 w5 3501 4001 :=
  oneRange _ _ 3501 500 (by decide +kernel)

private theorem pass15_4001 : Range w1 w5 4001 4501 :=
  oneRange _ _ 4001 500 (by decide +kernel)

private theorem pass15_4501 : Range w1 w5 4501 5001 :=
  oneRange _ _ 4501 500 (by decide +kernel)

private theorem pass15_5001 : Range w1 w5 5001 5501 :=
  oneRange _ _ 5001 500 (by decide +kernel)

private theorem pass15_5501 : Range w1 w5 5501 6001 :=
  oneRange _ _ 5501 500 (by decide +kernel)

private theorem pass15_6001 : Range w1 w5 6001 6501 :=
  oneRange _ _ 6001 500 (by decide +kernel)

private theorem pass15_6501 : Range w1 w5 6501 7001 :=
  oneRange _ _ 6501 500 (by decide +kernel)

private theorem pass15_7001 : Range w1 w5 7001 7501 :=
  oneRange _ _ 7001 500 (by decide +kernel)

private theorem pass15_7501 : Range w1 w5 7501 8001 :=
  oneRange _ _ 7501 500 (by decide +kernel)

private theorem pass15_8001 : Range w1 w5 8001 8501 :=
  oneRange _ _ 8001 500 (by decide +kernel)

private theorem pass15_8501 : Range w1 w5 8501 9001 :=
  oneRange _ _ 8501 500 (by decide +kernel)

private theorem pass15_9001 : Range w1 w5 9001 9501 :=
  oneRange _ _ 9001 500 (by decide +kernel)

private theorem pass15_9501 : Range w1 w5 9501 10001 :=
  oneRange _ _ 9501 500 (by decide +kernel)

private theorem pass15_10001 : Range w1 w5 10001 10501 :=
  oneRange _ _ 10001 500 (by decide +kernel)

private theorem pass15_10501 : Range w1 w5 10501 11001 :=
  oneRange _ _ 10501 500 (by decide +kernel)

private theorem pass15_11001 : Range w1 w5 11001 11501 :=
  oneRange _ _ 11001 500 (by decide +kernel)

private theorem pass15_11501 : Range w1 w5 11501 12001 :=
  oneRange _ _ 11501 500 (by decide +kernel)

private theorem pass15_12001 : Range w1 w5 12001 12501 :=
  oneRange _ _ 12001 500 (by decide +kernel)

private theorem pass15_12501 : Range w1 w5 12501 13001 :=
  oneRange _ _ 12501 500 (by decide +kernel)

private theorem pass15_13001 : Range w1 w5 13001 13501 :=
  oneRange _ _ 13001 500 (by decide +kernel)

private theorem pass15_13501 : Range w1 w5 13501 14001 :=
  oneRange _ _ 13501 500 (by decide +kernel)

private theorem pass15_14001 : Range w1 w5 14001 14501 :=
  oneRange _ _ 14001 500 (by decide +kernel)

private theorem pass15_14501 : Range w1 w5 14501 15001 :=
  oneRange _ _ 14501 500 (by decide +kernel)

private theorem pass15_15001 : Range w1 w5 15001 15501 :=
  oneRange _ _ 15001 500 (by decide +kernel)

private theorem pass15_15501 : Range w1 w5 15501 16001 :=
  oneRange _ _ 15501 500 (by decide +kernel)

private theorem pass15_16001 : Range w1 w5 16001 16501 :=
  oneRange _ _ 16001 500 (by decide +kernel)

private theorem pass15_16501 : Range w1 w5 16501 17001 :=
  oneRange _ _ 16501 500 (by decide +kernel)

private theorem pass15_17001 : Range w1 w5 17001 17501 :=
  oneRange _ _ 17001 500 (by decide +kernel)

private theorem pass15_17501 : Range w1 w5 17501 18001 :=
  oneRange _ _ 17501 500 (by decide +kernel)

private theorem pass15_18001 : Range w1 w5 18001 18501 :=
  oneRange _ _ 18001 500 (by decide +kernel)

private theorem pass15_18501 : Range w1 w5 18501 19001 :=
  oneRange _ _ 18501 500 (by decide +kernel)

private theorem pass15_19001 : Range w1 w5 19001 19501 :=
  oneRange _ _ 19001 500 (by decide +kernel)

private theorem pass15_19501 : Range w1 w5 19501 20001 :=
  oneRange _ _ 19501 500 (by decide +kernel)

private theorem pass15_20001 : Range w1 w5 20001 20501 :=
  oneRange _ _ 20001 500 (by decide +kernel)

private theorem pass15_20501 : Range w1 w5 20501 21001 :=
  oneRange _ _ 20501 500 (by decide +kernel)

private theorem pass15_21001 : Range w1 w5 21001 21501 :=
  oneRange _ _ 21001 500 (by decide +kernel)

private theorem pass15_21501 : Range w1 w5 21501 22001 :=
  oneRange _ _ 21501 500 (by decide +kernel)

private theorem pass15_22001 : Range w1 w5 22001 22501 :=
  oneRange _ _ 22001 500 (by decide +kernel)

private theorem pass15_22501 : Range w1 w5 22501 23001 :=
  oneRange _ _ 22501 500 (by decide +kernel)

private theorem pass15_23001 : Range w1 w5 23001 23501 :=
  oneRange _ _ 23001 500 (by decide +kernel)

private theorem pass15_23501 : Range w1 w5 23501 24001 :=
  oneRange _ _ 23501 500 (by decide +kernel)

private theorem pass15_24001 : Range w1 w5 24001 24501 :=
  oneRange _ _ 24001 500 (by decide +kernel)

private theorem pass15_24501 : Range w1 w5 24501 25001 :=
  oneRange _ _ 24501 500 (by decide +kernel)

private theorem pass15_25001 : Range w1 w5 25001 25501 :=
  oneRange _ _ 25001 500 (by decide +kernel)

private theorem pass15_25501 : Range w1 w5 25501 26001 :=
  oneRange _ _ 25501 500 (by decide +kernel)

private theorem pass15_26001 : Range w1 w5 26001 26501 :=
  oneRange _ _ 26001 500 (by decide +kernel)

private theorem pass15_26501 : Range w1 w5 26501 27001 :=
  oneRange _ _ 26501 500 (by decide +kernel)

private theorem pass15_27001 : Range w1 w5 27001 27501 :=
  oneRange _ _ 27001 500 (by decide +kernel)

private theorem pass15_27501 : Range w1 w5 27501 28001 :=
  oneRange _ _ 27501 500 (by decide +kernel)

private theorem pass15_28001 : Range w1 w5 28001 28501 :=
  oneRange _ _ 28001 500 (by decide +kernel)

private theorem pass15_28501 : Range w1 w5 28501 29001 :=
  oneRange _ _ 28501 500 (by decide +kernel)

private theorem pass15_29001 : Range w1 w5 29001 29501 :=
  oneRange _ _ 29001 500 (by decide +kernel)

private theorem pass15_29501 : Range w1 w5 29501 30001 :=
  oneRange _ _ 29501 500 (by decide +kernel)

private theorem pass15_30001 : Range w1 w5 30001 30501 :=
  oneRange _ _ 30001 500 (by decide +kernel)

private theorem pass15_30501 : Range w1 w5 30501 31001 :=
  oneRange _ _ 30501 500 (by decide +kernel)

private theorem pass15_31001 : Range w1 w5 31001 31501 :=
  oneRange _ _ 31001 500 (by decide +kernel)

private theorem pass15_31501 : Range w1 w5 31501 32001 :=
  oneRange _ _ 31501 500 (by decide +kernel)

private theorem pass15_32001 : Range w1 w5 32001 32501 :=
  oneRange _ _ 32001 500 (by decide +kernel)

private theorem pass15_32501 : Range w1 w5 32501 33001 :=
  oneRange _ _ 32501 500 (by decide +kernel)

private theorem pass15_33001 : Range w1 w5 33001 33501 :=
  oneRange _ _ 33001 500 (by decide +kernel)

private theorem pass15_33501 : Range w1 w5 33501 34001 :=
  oneRange _ _ 33501 500 (by decide +kernel)

private theorem pass15_34001 : Range w1 w5 34001 34501 :=
  oneRange _ _ 34001 500 (by decide +kernel)

private theorem pass15_34501 : Range w1 w5 34501 35001 :=
  oneRange _ _ 34501 500 (by decide +kernel)

private theorem pass15_35001 : Range w1 w5 35001 35360 :=
  oneRange _ _ 35001 359 (by decide +kernel)

theorem safe15 : Range w1 w5 1 35360 :=
  (merge (merge (merge (merge (merge (merge pass15_1 pass15_501) (merge pass15_1001 pass15_1501)) (merge (merge pass15_2001 pass15_2501) (merge pass15_3001 pass15_3501))) (merge (merge (merge pass15_4001 pass15_4501) (merge pass15_5001 pass15_5501)) (merge (merge pass15_6001 pass15_6501) (merge pass15_7001 (merge pass15_7501 pass15_8001))))) (merge (merge (merge (merge pass15_8501 pass15_9001) (merge pass15_9501 pass15_10001)) (merge (merge pass15_10501 pass15_11001) (merge pass15_11501 (merge pass15_12001 pass15_12501)))) (merge (merge (merge pass15_13001 pass15_13501) (merge pass15_14001 pass15_14501)) (merge (merge pass15_15001 pass15_15501) (merge pass15_16001 (merge pass15_16501 pass15_17001)))))) (merge (merge (merge (merge (merge pass15_17501 pass15_18001) (merge pass15_18501 pass15_19001)) (merge (merge pass15_19501 pass15_20001) (merge pass15_20501 (merge pass15_21001 pass15_21501)))) (merge (merge (merge pass15_22001 pass15_22501) (merge pass15_23001 pass15_23501)) (merge (merge pass15_24001 pass15_24501) (merge pass15_25001 (merge pass15_25501 pass15_26001))))) (merge (merge (merge (merge pass15_26501 pass15_27001) (merge pass15_27501 pass15_28001)) (merge (merge pass15_28501 pass15_29001) (merge pass15_29501 (merge pass15_30001 pass15_30501)))) (merge (merge (merge pass15_31001 pass15_31501) (merge pass15_32001 pass15_32501)) (merge (merge pass15_33001 pass15_33501) (merge pass15_34001 (merge pass15_34501 pass15_35001)))))))

end Five.E45
