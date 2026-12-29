CXX      ?= g++
CXXFLAGS ?= -O3 -std=c++17 -march=native -fopenmp -Wall -Wextra -Wno-unused-variable
TARGET   := groestl512_cert
SRC      := groestl512_5r_all3K_certifier.cpp

.PHONY: all test clean

all: $(TARGET)

$(TARGET): $(SRC)
	$(CXX) $(CXXFLAGS) -o $(TARGET) $(SRC)

test: $(TARGET)
	./$(TARGET) --self-test

clean:
	rm -f $(TARGET) $(TARGET).exe
